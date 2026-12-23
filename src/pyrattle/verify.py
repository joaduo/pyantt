"""End-to-end verification: Python source -> AnTT project -> `antt check`."""

from __future__ import annotations

import os
import shutil
import subprocess
import tempfile
from dataclasses import dataclass, field
from pathlib import Path

from . import backend
from .errors import PyrattleError
from .frontend import parse_file
from .ir import Function


def _bundled_dir() -> Path:
    """Where a bundled antt `lib/` + `bin/antt` may live."""
    return Path.home() / ".local" / "share" / "pyrattle"


def resolve_antt_home(explicit: str | None = None) -> Path:
    """Locate the AnTT repository root (the dir containing `lib/`).

    Accepts the antt repo root, its `lib/` dir, or `lib/native/`; mounts are
    derived as `<root>/lib` (std) and `<root>/lib/native` (native).
    """
    candidates: list[Path] = []
    if explicit:
        candidates.append(Path(explicit).expanduser())
    for var in ("PYRATTLE_ANTT_HOME", "ANTT_HOME"):
        if os.environ.get(var):
            candidates.append(Path(os.environ[var]).expanduser())
    for cand in candidates:
        for d in (cand, cand.parent, cand.parent.parent):
            if (d / "lib" / "antt-project.json").is_file():
                return d
        if (cand / "antt-project.json").is_file() and (cand / "src").is_dir():
            return cand.parent
    # bundled copy: `lib/` + `bin/antt` under the user data dir
    bundled = _bundled_dir()
    if (bundled / "lib" / "antt-project.json").is_file():
        return bundled
    raise PyrattleError(
        "cannot locate the AnTT libraries. Pass --antt-home / set ANTT_HOME "
        "to the antt repository root or its lib/ directory "
        "(e.g. a checkout of github.com/anthropics/rattle/antt)."
    )


def resolve_antt_bin(explicit: str | None = None) -> str:
    if explicit:
        p = Path(explicit).expanduser()
        if p.is_file():
            return str(p)
        raise PyrattleError(f"--antt-bin {explicit} is not a file")
    for var in ("PYRATTLE_ANTT_BIN", "ANTT_BIN"):
        if os.environ.get(var):
            return os.environ[var]
    found = shutil.which("antt")
    if found:
        return found
    # common case: antt built from a rattle checkout
    home = os.environ.get("PYRATTLE_ANTT_HOME") or os.environ.get("ANTT_HOME")
    if home:
        for cand in (Path(home) / "target" / "release" / "antt", Path(home) / "antt" / "target" / "release" / "antt"):
            if cand.is_file():
                return str(cand)
    bundled = _bundled_dir() / "bin" / "antt"
    if bundled.is_file():
        return str(bundled)
    raise PyrattleError(
        "cannot find the `antt` binary. Build it (`cargo build --release -p antt` "
        "in the antt crate), put it on PATH, or set ANTT_BIN / --antt-bin."
    )


@dataclass
class VerifyResult:
    functions: list[Function] = field(default_factory=list)
    project_dir: Path | None = None
    returncode: int | None = None
    stdout: str = ""
    stderr: str = ""
    kept: bool = False


def collect_functions(paths: list[str | Path]) -> list[Function]:
    functions: list[Function] = []
    for p in paths:
        functions.extend(parse_file(p))
    return functions


def emit_project(functions: list[Function], outdir: str | Path, antt_home: str | Path) -> Path:
    """Write the AnTT project for `functions` into `outdir`.

    `outdir` is managed: stale `.antt` files under `src/` are removed first,
    because `antt check` reads every `.antt` it finds there.
    """
    outdir = Path(outdir)
    src = outdir / "src"
    if src.is_dir():
        for stale in src.glob("*.antt"):
            stale.unlink()
    files = backend.render_project(functions, str(antt_home))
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
) -> VerifyResult:
    """Parse, emit and check. `outdir=None` uses a temporary directory."""
    functions = collect_functions(paths)
    result = VerifyResult(functions=functions)
    if not functions:
        return result

    home = resolve_antt_home(antt_home)
    binary = resolve_antt_bin(antt_bin)

    tmp: tempfile.TemporaryDirectory[str] | None = None
    if outdir is not None:
        project_dir = Path(outdir)
        emit_project(functions, project_dir, home)
        result.project_dir = project_dir
        result.kept = True
    else:
        tmp = tempfile.TemporaryDirectory(prefix="pyrattle-")
        project_dir = Path(tmp.name)
        emit_project(functions, project_dir, home)
        result.project_dir = project_dir
        result.kept = keep

    try:
        proc = subprocess.run(
            [binary, "check", str(project_dir)],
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
