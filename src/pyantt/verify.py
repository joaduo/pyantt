"""End-to-end verification: Python source -> AnTT project -> `antt check`."""

from __future__ import annotations

import os
import shutil
import subprocess
import tempfile
from dataclasses import dataclass, field
from pathlib import Path

from . import backend
from .errors import PyanttError
from .frontend import parse_package
from .ir import Function, SpecDecl
from .warnings import DeltaWarning, Warnings


def _bundled_dir() -> Path:
    """Where a bundled antt `lib/` + `bin/antt` may live."""
    return Path.home() / ".local" / "share" / "pyantt"


def _pkg_native_dir() -> Path:
    """An antt `lib/` + `bin/antt` vendored inside the installed wheel.

    Platform-tagged wheels ship the payload at `pyantt/_native/` (see
    `scripts/stage_native.py`); source and binary-free installs simply
    lack the directory.
    """
    return Path(__file__).resolve().parent / "_native"


def resolve_antt_home(explicit: str | None = None) -> Path:
    """Locate the AnTT repository root (the dir containing `lib/`).

    Accepts the antt repo root, its `lib/` dir, or `lib/native/`; mounts are
    derived as `<root>/lib` (std) and `<root>/lib/native` (native).
    """
    candidates: list[Path] = []
    if explicit:
        candidates.append(Path(explicit).expanduser())
    for var in ("PYANTT_ANTT_HOME", "ANTT_HOME"):
        if os.environ.get(var):
            candidates.append(Path(os.environ[var]).expanduser())
    for cand in candidates:
        for d in (cand, cand.parent, cand.parent.parent):
            if (d / "lib" / "antt-project.json").is_file():
                return d
        if (cand / "antt-project.json").is_file() and (cand / "src").is_dir():
            return cand.parent
    # vendored payload first, then the bundled copy in the user data dir
    for bundled in (_pkg_native_dir(), _bundled_dir()):
        if (bundled / "lib" / "antt-project.json").is_file():
            return bundled
    raise PyanttError(
        "cannot locate the AnTT libraries. Pass --antt-home / set ANTT_HOME "
        "to the antt repository root or its lib/ directory "
        "(e.g. a checkout of github.com/anthropics/rattle/antt), or install "
        "the pyantt wheel — it bundles them (the sdist does not). "
        "The libraries are needed even for `pyantt emit`; only `show` works without them."
    )


def resolve_antt_bin(explicit: str | None = None) -> str:
    if explicit:
        p = Path(explicit).expanduser()
        if p.is_file():
            return str(p)
        raise PyanttError(f"--antt-bin {explicit} is not a file")
    for var in ("PYANTT_ANTT_BIN", "ANTT_BIN"):
        if os.environ.get(var):
            return os.environ[var]
    found = shutil.which("antt")
    if found:
        return found
    # common case: antt built from a rattle checkout
    home = os.environ.get("PYANTT_ANTT_HOME") or os.environ.get("ANTT_HOME")
    if home:
        for cand in (Path(home) / "target" / "release" / "antt", Path(home) / "antt" / "target" / "release" / "antt"):
            if cand.is_file():
                return str(cand)
    for d in (_pkg_native_dir(), _bundled_dir()):
        bundled = d / "bin" / "antt"
        if bundled.is_file():
            return str(bundled)
    raise PyanttError(
        "cannot find the `antt` binary. Build it (`cargo build --release -p antt` "
        "in a checkout of github.com/anthropics/rattle), put it on PATH, or set "
        "ANTT_BIN / --antt-bin — the platform wheels bundle it. "
        "To translate without verifying, run `pyantt emit <files> -o <dir>` "
        "(needs the AnTT libraries, not the binary)."
    )


@dataclass
class VerifyResult:
    functions: list[Function | SpecDecl] = field(default_factory=list)
    project_dir: Path | None = None
    returncode: int | None = None
    stdout: str = ""
    stderr: str = ""
    kept: bool = False
    warnings: list[DeltaWarning] = field(default_factory=list)


def collect_functions(
    paths: list[str | Path], warnings: Warnings | None = None
) -> list[Function | SpecDecl]:
    """Parse `paths` — files and/or directories — as one checked package.

    A directory argument is the package root (all `*.py` under it);
    a file argument contributes its parent as the root. Every argument
    must agree on one root — files from different directories cannot be
    checked together. `warnings`, when given, collects semantic-delta
    warnings found while lowering (docs/subset.md §3.3).
    """
    files: list[Path] = []
    roots: list[Path] = []
    for p in map(Path, paths):
        if p.is_dir():
            files += sorted(p.rglob("*.py"))
            roots.append(p.resolve())
        else:
            files.append(p)
            roots.append(p.parent.resolve())
    if not files:
        return []
    root = roots[0]
    for other in roots[1:]:
        if other != root:
            raise PyanttError(
                "inputs must share one checked root — got files from "
                f"both `{root}` and `{other}` (pass a package directory, "
                "or files from a single directory)"
            )
    seen: set[Path] = set()
    files = [f for f in files if not (f.resolve() in seen or seen.add(f.resolve()))]
    return parse_package(root, files, warnings)


def emit_project(
    functions: list[Function | SpecDecl],
    outdir: str | Path,
    antt_home: str | Path,
    holes: bool = False,
) -> Path:
    """Write the AnTT project for `functions` into `outdir`.

    `outdir` is managed: stale `.antt` files under `src/` are removed first,
    because `antt check` reads every `.antt` it finds there. With `holes`,
    every `*_spec` proof is emitted as a named hole `?<spec>` instead of
    the tactic cascade (all-manual mode; check with `--allow-holes`).
    """
    outdir = Path(outdir)
    src = outdir / "src"
    if src.is_dir():
        for stale in src.glob("*.antt"):
            stale.unlink()
    files = backend.render_project(functions, str(antt_home), holes=holes)
    for rel, text in files.items():
        dest = outdir / rel
        dest.parent.mkdir(parents=True, exist_ok=True)
        dest.write_text(text, encoding="utf-8")
    return outdir


def verify(
    paths: list[str | Path],
    outdir: str | Path | None = None,
    antt_home: str | None = None,
    antt_bin: str | None = None,
    keep: bool = False,
    holes: bool = False,
    antt_args: list[str] | tuple[str, ...] = (),
) -> VerifyResult:
    """Parse, emit and check. `outdir=None` uses a temporary directory.

    `antt_args` are extra flags forwarded verbatim to `antt check`
    (e.g. `--allow-holes`, `--goals`, `--step-limit N`, `-j N`).
    """
    warnings = Warnings()
    functions = collect_functions(paths, warnings=warnings)
    result = VerifyResult(functions=functions, warnings=warnings.items)
    if not functions:
        return result

    home = resolve_antt_home(antt_home)
    binary = resolve_antt_bin(antt_bin)

    tmp: tempfile.TemporaryDirectory[str] | None = None
    if outdir is not None:
        project_dir = Path(outdir)
        emit_project(functions, project_dir, home, holes=holes)
        result.project_dir = project_dir
        result.kept = True
    else:
        tmp = tempfile.TemporaryDirectory(prefix="pyantt-")
        project_dir = Path(tmp.name)
        emit_project(functions, project_dir, home, holes=holes)
        result.project_dir = project_dir
        result.kept = keep

    try:
        proc = subprocess.run(
            [binary, "check", *antt_args, str(project_dir)],
            capture_output=True,
            text=True,
        )
    finally:
        if tmp is not None and not keep:
            tmp.cleanup()
        elif tmp is not None:
            result._tmp = tmp  # type: ignore[attr-defined]
    result.returncode = proc.returncode
    result.stdout = proc.stdout
    result.stderr = proc.stderr
    return result


def verify_project(
    project_dir: str | Path,
    antt_home: str | None = None,
    antt_bin: str | None = None,
    antt_args: list[str] | tuple[str, ...] = (),
) -> VerifyResult:
    """Run `antt check` on an already-emitted (possibly hand-edited) project.

    No frontend runs: this is the manual-proof channel. Emit with
    `emit_project`/`pyantt emit`, edit `src/*.antt` in place, then check
    the directory again — re-emitting would wipe the edits.
    """
    project_dir = Path(project_dir)
    if not project_dir.is_dir():
        raise PyanttError(f"no such project directory: {project_dir}")
    if not (project_dir / "antt-project.json").is_file():
        raise PyanttError(f"not an AnTT project (no antt-project.json): {project_dir}")
    resolve_antt_home(antt_home)
    binary = resolve_antt_bin(antt_bin)
    proc = subprocess.run(
        [binary, "check", *antt_args, str(project_dir)],
        capture_output=True,
        text=True,
    )
    return VerifyResult(
        project_dir=project_dir,
        returncode=proc.returncode,
        stdout=proc.stdout,
        stderr=proc.stderr,
        kept=True,
    )
