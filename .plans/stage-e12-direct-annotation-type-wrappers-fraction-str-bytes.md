<!-- project: pyantt -->

# Stage E12 — direct-annotation type wrappers: Fraction, str, bytes

**Status: done** — `uv run pytest tests/ -q` green (513 tests).

Landed: `Sort.RAT` + `Ty.RAT`/`Ty.STR`/`Ty.BYTES` (`ty.listish` covers
all three list-sorted kinds); `fractions.Fraction` → `native.Rat` `ℚ`
(rat ops emit aliased `radd`/`rsub`/`rmul`/`rdiv`/`rpow`/`rneg`,
`rle`/`rlt`/`reqb`/`rltb`/`rleb` for compares, `r*`-lemma aliases
registered for `tactics=` scanning); `str`/`bytes` → `List ℤ` code
points (literals, `+` concat in bodies *and* contracts, `len`,
`get_elem?` indexing, `for c in s`, `all(… for b in v.data)` bounds).
Docs `docs/subset.md` (type table, feature bullets, §3.3 deltas,
rejection list), `docs/rattle-comparison.md` verdict row, `AGENTS.md`
type line updated. `examples/fraction_money.py` verifies (6 fns).
38 unit tests + 10 e2e tests added.

Boundaries found (documented in §3.3): `rle`/`rlt` props aren't
`omega`-readable — order ensures need `tactics=` (`search rle_trans`,
`grind (linear, rle_refl)` work); `≡` on ℚ needs `sound`-based proofs
for non-definitional goals (manual channel — `first_of` only takes
tactic calls, so `sound refl` can't ride `tactics=`); `x**k` goals
likewise (`computes` unfolding unreachable); `for`-sum nonneg over
bytes is the same E-shadow premise boundary as int lists.

# Stage E12 — direct-annotation type wrappers: `Fraction`, `str`, `bytes`

## Context

Decision (§8A+C, §H hybrid): map Python types directly onto already-
proved AnTT libraries — no wrapper class where no range constraint
exists. `pa.antt` covers hand-written needs. Semantic deltas are
handled by warnings (E14), documented for now.

Targets this stage (highest value first):

1. **`fractions.Fraction` → `native.Rat`** — exact rational
   arithmetic; the financial-math goal. Needs Rat-sort operators in
   the contract AST (`contracts.py` extension, per the wrapper
   table).
2. **`str` → `List ℕ` code points** — reuses landed list machinery;
   literals lower to code-point lists.
3. **`bytes` → bounded `List ℕ`** — elements 0–255; bounds via
   `requires` for now (the explicit bounded wrapper is E13 if needed).

Deferred: `str` → `native.Str`/`native-text` (rich text lemmas) —
revisit when string-heavy verified code appears.

## Syntax

```python
from fractions import Fraction

def add(x: Fraction, y: Fraction) -> Fraction:
    return x + y

@pa.contract(ensures=pa.len(pa.var.s) >= pa.len(pa.var.pre))
def strip(s: str, pre: str) -> str: ...

def crc(data: bytes) -> int: ...
```

## Implementation notes

- `frontend.py`/`contracts.py`: recognize `Fraction`, `str`, `bytes`
  annotations → new sorts `RAT`, `STR`(=list-of-int surface),
  `BYTES`(=bounded list surface). `str`/`bytes` can initially reuse
  `Ty.list(Ty.INT)` with a marker for element bounds on bytes.
- `contracts.py`: Rat-sort operators `+ - * /` (and comparisons) in
  contract expressions over Rat-typed vars; `pa.len`, indexing etc.
  for str/bytes via existing list contract nodes.
- `body.py`: arithmetic on Fraction operands lowers to Rat ops;
  str/bytes literals lower to list literals (str → code points,
  bytes → bounded ints); `len(s)` already works.
- Division: Rat `/` needs nonzero-denominator handling — check how
  AnTT `native.Rat` models it; likely `requires` denominator ≠ 0 or
  a total junk-value convention — pick what the lib provides and
  document the delta (Python raises ZeroDivisionError).
- `str` methods (`.upper()`, `.split()`, etc.): reject for v1 —
  only literals, len, indexing/iteration via existing list forms.
- Semantic deltas to document in `docs/subset.md` §3.3: Fraction
  auto-reduction, no float mixing, division-by-zero convention;
  bytes element bounds.

## Tests

- Unit: annotation→sort mapping, Rat contract ops, literal lowering,
  rejections (str methods, float+Fraction mixing).
- E2E: a Fraction contract verifying rational arithmetic (e.g.
  `add` associativity-ish fact the solver/lib can close); str len
  contract; bytes bounded iteration.
- Example under `examples/` (a small financial-math Fraction
  function is ideal).

## Verification

`uv run pytest tests/ -q` green.

