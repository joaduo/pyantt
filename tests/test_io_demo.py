"""Runtime tests for examples/io_demo.py — the trusted base.

These exercise the *real* I/O implementations that the verified
`@pa.contract` functions are rebound to at the bottom of the module.
PyAnTT verifies only the contract view (`examples/io_specs/` specs,
admitted by `?` holes); this test is what keeps the executable side
honest — a wrapper that does no real I/O would still "verify".
"""

from __future__ import annotations

import importlib.util
from pathlib import Path

import pytest


def _load_io_demo():
    path = Path(__file__).resolve().parent.parent / "examples" / "io_demo.py"
    spec = importlib.util.spec_from_file_location("io_demo", path)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


@pytest.fixture()
def io_demo():
    return _load_io_demo()


def test_read_file_reads_real_bytes(io_demo, tmp_path):
    f = tmp_path / "data.txt"
    f.write_bytes(b"alpha\nbeta\ngamma\n")
    ok, content = io_demo.read_file(str(f))
    assert ok is True
    assert content == list(b"alpha\nbeta\ngamma\n")


def test_read_file_missing_returns_failure(io_demo, tmp_path):
    ok, content = io_demo.read_file(str(tmp_path / "nope.txt"))
    assert ok is False
    assert content == []


def test_count_lines_counts_newlines(io_demo, tmp_path):
    f = tmp_path / "data.txt"
    f.write_bytes(b"alpha\nbeta\ngamma\n")
    assert io_demo.count_lines(str(f)) == 3


def test_count_lines_missing_is_none(io_demo, tmp_path):
    assert io_demo.count_lines(str(tmp_path / "nope.txt")) is None


def test_count_nl_pure(io_demo):
    assert io_demo.count_nl(list(b"a\nb\n")) == 2
    assert io_demo.count_nl(list(b"no newlines")) == 0
