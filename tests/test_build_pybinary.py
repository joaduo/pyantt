"""Tests for scripts/build_pybinary.py — the pyantt-binary payload wheel.

Builds a wheel from a fake antt binary and asserts the zip layout,
metadata, RECORD hashes and executable bit — no real antt needed.
"""

from __future__ import annotations

import base64
import hashlib
import stat
import sys
import zipfile
from pathlib import Path

import pytest

sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "scripts"))
import build_pybinary  # noqa: E402


def _fake_antt(tmp_path: Path) -> Path:
    bin_path = tmp_path / "fake-antt"
    bin_path.write_bytes(b"\x7fELF fake antt binary\x00" * 100)
    bin_path.chmod(0o755)
    return bin_path


def _build(tmp_path: Path, tag: str = "py3-none-macosx_11_0_arm64") -> Path:
    out = tmp_path / "dist"
    return build_pybinary.build(
        _fake_antt(tmp_path), "1.2.3", tag, out
    )


def test_wheel_name_and_layout(tmp_path: Path) -> None:
    wheel = _build(tmp_path)
    assert wheel.name == "pyantt_binary-1.2.3-py3-none-macosx_11_0_arm64.whl"
    with zipfile.ZipFile(wheel) as zf:
        names = set(zf.namelist())
    assert names == {
        "pyantt/_native/bin/antt",
        "pyantt_binary-1.2.3.dist-info/METADATA",
        "pyantt_binary-1.2.3.dist-info/WHEEL",
        "pyantt_binary-1.2.3.dist-info/RECORD",
    }


def test_metadata_declares_pyantt_dependency(tmp_path: Path) -> None:
    wheel = _build(tmp_path)
    with zipfile.ZipFile(wheel) as zf:
        meta = zf.read("pyantt_binary-1.2.3.dist-info/METADATA").decode()
        wheel_meta = zf.read("pyantt_binary-1.2.3.dist-info/WHEEL").decode()
    assert "Name: pyantt-binary" in meta
    assert "Version: 1.2.3" in meta
    assert "Requires-Dist: pyantt\n" in meta
    assert "Tag: py3-none-macosx_11_0_arm64" in wheel_meta


def test_record_hashes_match_contents(tmp_path: Path) -> None:
    wheel = _build(tmp_path)
    with zipfile.ZipFile(wheel) as zf:
        record = zf.read("pyantt_binary-1.2.3.dist-info/RECORD").decode()
        for line in record.strip().splitlines():
            name, hash_spec, size = line.split(",")
            if not hash_spec:
                assert name.endswith("RECORD")
                continue
            algo, _, b64 = hash_spec.partition("=")
            assert algo == "sha256"
            data = zf.read(name)
            digest = base64.urlsafe_b64encode(
                hashlib.sha256(data).digest()
            ).rstrip(b"=").decode()
            assert b64 == digest
            assert int(size) == len(data)


def test_executable_bit_preserved(tmp_path: Path) -> None:
    wheel = _build(tmp_path)
    with zipfile.ZipFile(wheel) as zf:
        info = zf.getinfo("pyantt/_native/bin/antt")
    mode = stat.S_IMODE(info.external_attr >> 16)
    assert mode & 0o111, "antt payload lost its executable bit"


def test_missing_binary_fails(tmp_path: Path) -> None:
    with pytest.raises(SystemExit, match="antt binary not found"):
        build_pybinary.build(tmp_path / "nope", "1.2.3", "py3-none-x", tmp_path)


def test_bad_tag_fails(tmp_path: Path) -> None:
    with pytest.raises(SystemExit, match="--tag"):
        build_pybinary.build(_fake_antt(tmp_path), "1.2.3", "bogus", tmp_path)
