"""Trusted I/O wrappers — reading a file inside a verified program.

`@pa.contract` functions can use basic I/O while staying verifiable:
each I/O primitive is a *trusted wrapper* — an ordinary contract
function whose spec is declared in a hand-written AnTT library
(`examples/io_specs/`) and admitted, not proven. `read_file`'s spec
proof is the named hole `?trusted_read_file`, admitted under
`pyantt check --allow-holes`; `io.specs.file_at` (the "what the file
contains" oracle the spec is written in) is a hole in the library.
Everything else — `count_nl`'s loop, `count_lines`'s plumbing — is
proved for real.

The wrapper bodies below are stand-ins the frontend can lower; they are
never executed. PyAnTT only lowers `@pa.contract` bodies, so the real
implementations live in plain `def`s at the bottom of the module and are
installed by rebinding — `tests/test_io_demo.py` exercises them for
real. A wrong spec would let every caller verify anyway: that is the
trust model, documented in docs/subset.md.

`read_file` returns the file's bytes as a `list[int]` — not `str` — so
that the *model* (`List ℤ` elements) and the *runtime* (ints) agree;
`str` iterates as one-character strings in Python but code-point `ℤ`s
in the model, which no honest body could process.
"""

import pyantt as pa

v = pa.var


@pa.contract(
    ensures=pa.antt("io_specs/src/specs.antt", "read_ok")(v.path, v.result),
    tactics=pa.tactics(term="?trusted_read_file"),
)
def read_file(path: str) -> tuple[bool, list[int]]:
    """TRUSTED wrapper — `(ok, bytes)`. `ok` stands in for `Option`
    (bodies can't extract an `Option` payload, so success rides in
    `.0`)."""
    return False, []


@pa.contract(
    ensures=pa.antt("io_specs/src/specs.antt", "counts_as")(v.result, v.text),
    tactics=pa.tactics("grind (linear, count_nl_loop_ch_spec, count_nl_n_fold)"),
    unfolds=pa.unfolds("io.specs.newline_count"),
)
def count_nl(text: list[int]) -> int:
    """Count `\n` bytes. Proven: the `for`-loop's generated
    `count_nl_n_fold` (`≡ foldr` characterization) plus the unfoldings
    bridge `count_nl text` to `io.specs.newline_count text`."""
    n = 0
    for ch in text:
        n = n + (1 if ch == 10 else 0)
    return n


@pa.contract(
    ensures=pa.antt("io_specs/src/specs.antt", "counted_ok")(v.path, v.result),
    tactics=pa.tactics("grind (linear)"),
)
def count_lines(path: str) -> int | None:
    """Proven modulo the trusted read: on `ok` the result is `some` of
    `newline_count (file_at path)`; on failure it is `none`."""
    ok, text = read_file(path)
    if not ok:
        return None
    return count_nl(text)


# ------------------------------------------------------------------
# Real implementations — pyantt never lowers plain `def`s, so real I/O
# lives here and is installed by rebinding. Runtime behavior is the
# trusted base: it is tested (tests/test_io_demo.py), not verified.
# ------------------------------------------------------------------


def _read_file_impl(path: str) -> tuple[bool, list[int]]:
    try:
        with open(path, "rb") as f:
            return True, list(f.read())
    except OSError:
        return False, []


read_file = _read_file_impl
