#!/usr/bin/env python3
"""Stage the vendored `pyantt/_native` payload (`lib/` + `bin/antt`).

The payload mirrors `~/.local/share/pyantt/`: a flat `lib/` holding the
std tree (`antt-project.json` + `src/`), `native`, `native-text`,
`solver`, `reals`, `reals-classical`, `ieee` (`RattleIeee`) and
`integers` (`RattleIntegers`) — every `antt-project.json` `mounts`
value rewritten to a path relative inside `lib/` — plus an executable
`bin/antt` and a `REVISION` file recording which rattle commit went in.

`--libs-only` stages `lib/` + `REVISION` without `bin/` — that is the
payload for the pure `py3-none-any` wheel, where `emit` works out of
the box and `check` still needs a user-supplied antt binary.

Sources:

- `--from DIR`: an already-assembled tree with the same shape (e.g.
  `~/.local/share/pyantt`) — copied with symlinks dereferenced.
- `--from-rattle DIR`: a checkout of anthropics/rattle — `antt/lib` plus
  `rattle/logic/semantics/{ieee,integers}` are flattened into `lib/`.
  The binary comes from `--antt-bin` or `DIR/antt/target/release/antt`.

The result is pointed at the wheel build with `PYANTT_NATIVE_DIR` (and
`PYANTT_WHEEL_TAG`) — see `hatch_build.py`.
"""

from __future__ import annotations

import argparse
import json
import os
import re
import shutil
import subprocess
import sys
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parent.parent
# Libraries flattened into lib/ that do not live under `antt/lib`
# upstream: name -> relative path inside a rattle checkout.
SEMANTICS_LIBS = {
    "ieee": Path("rattle/logic/semantics/ieee"),
    "integers": Path("rattle/logic/semantics/integers"),
}


def _fail(msg: str) -> "SystemExit":
    return SystemExit(f"stage_native: error: {msg}")


def read_pin(path: Path) -> tuple[str | None, str | None]:
    """Parse `sha=`/`date=` lines from a `.github/antt-pin`-style file."""
    if not path.is_file():
        return None, None
    text = path.read_text()
    sha = re.search(r"^sha=([0-9a-f]{40})", text, re.M)
    date = re.search(r"^date=([0-9]{4}-[0-9]{2}-[0-9]{2})", text, re.M)
    return (sha.group(1) if sha else None, date.group(1) if date else None)


def copy_tree(src: Path, dst: Path) -> None:
    """`copytree` with symlinks dereferenced and a clear error."""
    if not src.is_dir():
        raise _fail(f"missing source directory: {src}")
    shutil.copytree(src, dst, symlinks=False)


def stage(
    out: Path,
    lib_src: Path,
    extra: dict[str, Path],
    antt_bin: Path | None,
    sha: str,
    date: str | None,
    source: str,
) -> None:
    """Assemble `out` = {lib, [bin/antt], REVISION} from the given inputs.

    `lib_src` is the std library root; `extra` maps additional lib
    subdir names to their source dirs (the `semantics` libs in a rattle
    checkout, empty for an already-bundled `--from` tree). `antt_bin`
    is None for `--libs-only` payloads.
    """
    if out.exists():
        shutil.rmtree(out)
    out_lib = out / "lib"
    copy_tree(lib_src, out_lib)
    for name, src in extra.items():
        copy_tree(src, out_lib / name)

    if antt_bin is not None:
        bin_dst = out / "bin" / "antt"
        bin_dst.parent.mkdir(parents=True, exist_ok=True)
        if not antt_bin.is_file():
            raise _fail(f"antt binary not found: {antt_bin}")
        shutil.copyfile(antt_bin.resolve(), bin_dst)
        bin_dst.chmod(0o755)

    # Mount-table: resolved source dir -> its dir inside out/lib. Mounts
    # in project files at the mountable depth (`lib/` and its direct
    # children) must all map; deeper project files (upstream `tests/` /
    # `examples/` subprojects, which pyantt never mounts) get their
    # mappable mounts rewritten and keep the rest verbatim — mirroring
    # the bundled reference copy.
    dest_of: dict[Path, Path] = {lib_src.resolve(): out_lib}
    for d in sorted(lib_src.iterdir()):
        if (d / "antt-project.json").is_file():
            dest_of[d.resolve()] = out_lib / d.name
    for name, src in extra.items():
        dest_of[src.resolve()] = out_lib / name

    def src_dir_for(rel: Path) -> Path:
        # Map a project dir inside out/lib back to its source dir.
        if rel.parts and rel.parts[0] in extra:
            return extra[rel.parts[0]] / Path(*rel.parts[1:])
        return lib_src / rel

    rewritten = 0
    for cfg in sorted(out_lib.rglob("antt-project.json")):
        rel = cfg.parent.relative_to(out_lib)
        mountable = len(rel.parts) <= 1
        src_dir = src_dir_for(rel)
        data = json.loads(cfg.read_text())
        mounts = data.get("mounts")
        if not mounts:
            continue
        changed = False
        for name, value in mounts.items():
            target = (src_dir / value).resolve()
            dest = dest_of.get(target)
            if dest is None:
                if mountable:
                    raise _fail(
                        f"{cfg}: mount {name}={value} resolves to {target}, "
                        "which is not one of the staged libraries"
                    )
                continue
            new = os.path.relpath(dest, cfg.parent)
            if new != value:
                mounts[name] = new
                rewritten += 1
                changed = True
        if changed:
            cfg.write_text(json.dumps(data, indent=2) + "\n")

    rev = out / "REVISION"
    lines = [f"sha={sha}", f"source={source}"]
    if date:
        lines.append(f"date={date}")
    rev.write_text("\n".join(lines) + "\n")

    print(
        f"staged {out}: {sha or 'unknown'} "
        f"({source}, {rewritten} mount(s) rewritten)"
    )


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    src = ap.add_mutually_exclusive_group(required=True)
    src.add_argument(
        "--from",
        dest="bundled",
        type=Path,
        help="already-assembled lib/+bin/ tree (e.g. ~/.local/share/pyantt)",
    )
    src.add_argument(
        "--from-rattle",
        dest="rattle",
        type=Path,
        help="checkout root of anthropics/rattle",
    )
    ap.add_argument(
        "--antt-bin",
        type=Path,
        help="antt binary (default: <rattle>/antt/target/release/antt; "
        "ignored with --libs-only)",
    )
    ap.add_argument(
        "--libs-only",
        action="store_true",
        help="stage lib/ + REVISION without bin/antt (pure py3-none-any wheel)",
    )
    ap.add_argument("--sha", help="rattle commit SHA recorded in REVISION")
    ap.add_argument("--date", help="date recorded in REVISION (YYYY-MM-DD)")
    ap.add_argument(
        "--sha-file",
        type=Path,
        default=REPO_ROOT / ".github" / "antt-pin",
        help="file with sha=/date= lines (default: .github/antt-pin)",
    )
    ap.add_argument(
        "--out",
        type=Path,
        default=REPO_ROOT / "build" / "_native",
        help="output directory (default: build/_native)",
    )
    args = ap.parse_args(argv)

    pin_sha, pin_date = read_pin(args.sha_file) if args.sha_file else (None, None)
    sha = args.sha or pin_sha or ""
    date = args.date or pin_date

    if args.bundled:
        root = args.bundled.expanduser()
        lib_src = root / "lib"
        antt_bin = (
            None if args.libs_only
            else args.antt_bin or root / "bin" / "antt"
        )
        if not sha:
            sha = read_pin(root / "REVISION")[0] or ""
        stage(out=args.out, lib_src=lib_src, extra={}, antt_bin=antt_bin,
              sha=sha or "unknown", date=date, source="bundled")
        return 0

    rattle = args.rattle.expanduser()
    lib_src = rattle / "antt" / "lib"
    extra = {name: rattle / rel for name, rel in SEMANTICS_LIBS.items()}
    antt_bin = (
        None if args.libs_only
        else args.antt_bin or rattle / "antt" / "target" / "release" / "antt"
    )
    if not sha:
        try:
            sha = subprocess.run(
                ["git", "-C", str(rattle), "rev-parse", "HEAD"],
                capture_output=True, text=True, check=True,
            ).stdout.strip()
        except (OSError, subprocess.CalledProcessError):
            sha = "unknown"
    stage(out=args.out, lib_src=lib_src, extra=extra, antt_bin=antt_bin,
          sha=sha, date=date, source="rattle")
    return 0


if __name__ == "__main__":
    sys.exit(main())
