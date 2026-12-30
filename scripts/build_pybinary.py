#!/usr/bin/env python3
"""Build the `pyantt-binary` payload wheel.

`pyantt-binary` is the optional-dependency payload behind
`pip install pyantt[binary]`: a platform wheel whose only payload is
`pyantt/_native/bin/antt` — the antt binary for one platform. It
declares `Requires-Dist: pyantt`, so the pure wheel (code +
`pyantt/_native/lib` + `REVISION`) is always installed alongside;
together they give a zero-setup `pyantt check`.

The file set is deliberately disjoint from the `pyantt` wheel: the
pure wheel owns `pyantt/_native/lib/**` + `pyantt/_native/REVISION`,
this wheel owns only `pyantt/_native/bin/antt` — two distributions
never write the same path, so pip's RECORD bookkeeping stays clean.

The wheel is assembled by hand (~one payload file does not justify a
second build backend): METADATA/WHEEL/RECORD are written directly and
the antt binary keeps its executable bit via the zip external
attributes.

Usage:
  scripts/build_pybinary.py --antt-bin PATH --version X.Y.Z \
      --tag py3-none-PLAT --out DIR

`--tag` is the full wheel tag triple, e.g.
`py3-none-macosx_11_0_arm64` or `py3-none-manylinux_2_28_x86_64` — the
same values PYANTT_WHEEL_TAG takes for the main wheel.
"""

from __future__ import annotations

import argparse
import base64
import hashlib
import os
import stat
import sys
import zipfile
from pathlib import Path

DIST_NAME = "pyantt-binary"
WHEEL_DIST = "pyantt_binary"  # normalized: - -> _ in wheel filenames
# Fixed timestamp keeps rebuilds of the same inputs byte-identical.
FIXED_DATE_TIME = (2020, 1, 1, 0, 0, 0)


def _fail(msg: str) -> "SystemExit":
    return SystemExit(f"build_pybinary: error: {msg}")


def _record_hash(data: bytes) -> str:
    digest = hashlib.sha256(data).digest()
    return "sha256=" + base64.urlsafe_b64encode(digest).rstrip(b"=").decode()


def _zip_info(arcname: str, mode: int) -> zipfile.ZipInfo:
    zi = zipfile.ZipInfo(arcname, date_time=FIXED_DATE_TIME)
    zi.compress_type = zipfile.ZIP_DEFLATED
    zi.external_attr = (stat.S_IFREG | mode) << 16
    return zi


def build(antt_bin: Path, version: str, tag: str, out_dir: Path) -> Path:
    if not antt_bin.is_file():
        raise _fail(f"antt binary not found: {antt_bin}")
    parts = tag.split("-", 2)
    if len(parts) != 3 or not all(parts):
        raise _fail(f"--tag must be py-abi-platform (got '{tag}')")
    py_tag, abi_tag, plat_tag = parts

    antt_data = antt_bin.read_bytes()
    antt_mode = stat.S_IMODE(antt_bin.stat().st_mode) or 0o755

    dist_info = f"{WHEEL_DIST}-{version}.dist-info"
    metadata = (
        "Metadata-Version: 2.1\n"
        "Name: pyantt-binary\n"
        f"Version: {version}\n"
        "Summary: Vendored antt binary payload for pyantt[binary]\n"
        "Requires-Dist: pyantt\n"
        "\n"
    ).encode()
    wheel_meta = (
        "Wheel-Version: 1.0\n"
        "Generator: pyantt scripts/build_pybinary.py\n"
        "Root-Is-Purelib: true\n"
        f"Tag: {tag}\n"
    ).encode()

    files = [
        ("pyantt/_native/bin/antt", antt_data, antt_mode),
        (f"{dist_info}/METADATA", metadata, 0o644),
        (f"{dist_info}/WHEEL", wheel_meta, 0o644),
    ]
    record_lines = [
        f"{name},{_record_hash(data)},{len(data)}" for name, data, _ in files
    ]
    record_lines.append(f"{dist_info}/RECORD,,")
    files.append(
        (f"{dist_info}/RECORD", ("\n".join(record_lines) + "\n").encode(), 0o644)
    )

    wheel_name = f"{WHEEL_DIST}-{version}-{tag}.whl"
    out_dir.mkdir(parents=True, exist_ok=True)
    wheel_path = out_dir / wheel_name
    with zipfile.ZipFile(wheel_path, "w") as zf:
        for name, data, mode in files:
            zi = _zip_info(name, mode)
            if name.endswith("/antt"):
                # ~48 MB of already-compiled code: stored, not deflated.
                zi.compress_type = zipfile.ZIP_STORED
            zf.writestr(zi, data)
    print(f"built {wheel_path} ({wheel_path.stat().st_size / 1e6:.1f} MB)")
    return wheel_path


def main(argv: list[str] | None = None) -> int:
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--antt-bin", type=Path, required=True,
                    help="path to the antt binary to vendor")
    ap.add_argument("--version", required=True,
                    help="distribution version (matches pyantt's)")
    ap.add_argument("--tag", required=True,
                    help="full wheel tag, e.g. py3-none-macosx_11_0_arm64")
    ap.add_argument("--out", type=Path, required=True,
                    help="output directory for the .whl")
    args = ap.parse_args(argv)

    version = args.version.lstrip("v")
    if "-" in version or "+" in version:
        raise _fail(f"version '{version}' must be PEP 440 plain (X.Y.Z[.postN])")
    build(args.antt_bin.expanduser(), version, args.tag, args.out.expanduser())
    return 0


if __name__ == "__main__":
    sys.exit(main())
