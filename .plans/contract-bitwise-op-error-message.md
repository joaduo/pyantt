<!-- project: pyantt -->

# contract-bitwise-op-error-message

# Improve bitwise-operator rejection in contract expressions

## Context

In `requires`/`ensures` contract expressions, Python's `and`/`or`
(`ast.BoolOp`) lower to the backend's `pand`/`por` proposition
connectives, but `|`/`&`/`^` (`ast.BitOr`/`BitAnd`/`BitXor` inside
`ast.BinOp`) fall through to the arithmetic operator table
(`INT_ARITH_OPS`), which only knows `+ - * // % **`. The result is a
generic error like:

```text
unsupported operator in contract: BitOr
(only + - * // % ** on integers, + - * / on floats)
```

— which never tells the user that `x | y` between two propositions was
probably meant as a boolean connective.

User decision: **do not** accept `|`/`&`/`^` as boolean aliases.
Accepting them on Bool/PROP operands but rejecting them on ints would
be confusing — the same token would mean different things depending on
operand sorts, and int bitwise ops genuinely can't be modeled (AnTT's
ℤ is unbounded and has no bitwise operations). Instead, improve the
error message.

## Goal

When a `BinOp` with `BitOr`/`BitAnd`/`BitXor` is rejected in a contract
expression, the error message should:

- state that bitwise operators are not supported;
- when **both** operands are boolean-ish (`Sort.BOOL` or `Sort.PROP`),
  additionally suggest the boolean keywords: use `or` instead of `|`,
  `and` instead of `&` (and note `^` has no boolean keyword equivalent —
  suggest rewriting with `and`/`or`/`not`, e.g. `a ^ b` ≡
  `(a and not b) or (not a and b)`);
- when operands are ints, keep the arithmetic-operator message but make
  clear `|`/`&`/`^` are bitwise, not arithmetic.

## Proposed work

1. In `contracts.py`'s `BinOp` handling (`_translate`, ~line 807),
   intercept `ast.BitOr`/`ast.BitAnd`/`ast.BitXor` **before** the
   `INT_ARITH_OPS` lookup and raise a dedicated `PyanttError` whose
   message branches on operand sorts:
   - both `Sort.BOOL`/`Sort.PROP` → "bitwise `|` is not supported in
     contracts — use `or` for boolean connective (bitwise ops on ints
     are not modeled either)";
   - otherwise → "`|`/`&`/`^` are bitwise operators and are not
     supported in contracts".
   - Keep the existing generic arithmetic message for the other
     unsupported ops.
2. Check `docs/subset.md` §3.3 (semantic deltas / unsupported
   surface) and add a line documenting that bitwise operators are
   rejected in contracts with the `and`/`or` recommendation.
3. Tests: add cases in `tests/test_frontend.py` (or wherever contract
   rejection tests live) asserting the new messages for `|`/`&`/`^`
   on bool-producing comparisons and on ints.

## Constraints

- English-only artifacts.
- No behavior change: `|` in **annotations** (`T | None`) is a
  different code path (`annotation_ty`) and must keep working — do not
  touch it.
- `and`/`or`/`not` semantics unchanged.

## Done when

- `pa.requires(a | b)`-style expressions fail with a message naming
  `or`/`and` as the boolean alternative.
- `x | y` on ints fails with a message naming bitwise ops as
  unsupported.
- New tests pass; `uv run pytest tests/test_frontend.py -q` green.

## Status — completed 2026-12-28

- `contracts.py`: `_BITWISE_OPS` table + interception of
  `BitOr`/`BitAnd`/`BitXor` ahead of the `INT_ARITH_OPS` lookup in
  `_translate`; both-operands-bool/PROP case names `or`/`and` (and the
  `a ^ b` ↔ `(a and not b) or (not a and b)` rewrite), all other
  operand sorts get "`|`/`&`/`^` are bitwise operators, not
  supported". `T | None` annotations untouched.
- `docs/subset.md`: contract-expression bullet + rejected-list entry
  now document the bitwise-op rejection.
- 4 new tests in `tests/test_frontend.py`
  (`test_contract_bitwise_*`); `uv run pytest tests/test_frontend.py -q`
  — 428 passed.

