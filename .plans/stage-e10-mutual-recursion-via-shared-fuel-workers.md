<!-- project: pyantt -->

# Stage E10 — mutual recursion via shared-fuel workers

# Stage E10 — mutual recursion via shared-fuel workers

**Status: done.** One deviation from the "Syntax" sketch below:
`decreases=(n, m)` is *rejected*, not a tuple measure. AnTT
termination-checks `mutual` blocks — a mutual call may only pass the
fuel var bound by the clause's own `suc` pattern — so every call
consumes exactly one unit of the caller's fuel and no lexicographic
fuel bound exists (chains holding component 1 constant are unbounded;
nested/second-level fuel is non-structural). The plan's own example is
inconsistent under every reading (`m` is nobody's parameter). v1:
one scalar `int` measure per member (explicit or auto-default); each
site obligates the callee's measure strictly below the caller's.

## Context

Decision (§14A): `f → g → f` cycles are currently rejected
("mutual recursion"). Chosen surface: fully automatic — the user
writes ordinary mutually-recursive Python; pyantt generates the joint
fuel encoding and size obligations. Fallback if too costly: a
Python-side proof surface (NOT hand-edited emitted `.antt`).

Prerequisite: E3 lemmas landed (mutual proofs need them); E8
cross-module helps but isn't required — v1 is same-module cycles.

## Syntax

```python
@pa.contract(decreases=(n, m))   # joint measure over the cycle
def is_even(n: int) -> bool:
    if n == 0: return True
    return is_odd(n - 1)

@pa.contract(decreases=(n, m))
def is_odd(n: int) -> bool:
    if n == 0: return False
    return is_even(n - 1)
```

`decreases=` takes a tuple measure lexicographic over the cycle's
params. Note: `is_even`/`is_odd` is the textbook case — when writing
tests/examples pick something that reads as practical terminating
mutual recursion (e.g. a small evaluator/descent pair).

## Implementation notes

- `frontend.py`: replace the cycle rejection with cycle detection —
  collect strongly-connected components of the call graph; each SCC
  of size ≥ 2 is a mutual-recursion group.
- `ir.py`/`backend.py`: emit one shared fuel worker per SCC (or one
  worker per function sharing a fuel param — pick whichever the
  existing `f_rec` encoding extends to cheapest). Each function's
  self-and-mutual calls consume fuel; cross-calls inside the group
  become worker calls.
- Size obligations: per call site across the cycle, prove the
  instantiated measure decreases — generalize the existing
  `f_size_i` mechanism to group measures.
- `decreases=(n, m)`: tuple/lexicographic measure — new IR for
  measure expressions; single-int `decreases=` keeps working.
- Functions outside the SCC calling into it use the public wrapper
  specs as today.
- Limits for v1: same-module SCCs only; no nested cycles; measure
  must be int-typed expressions over params.

## Tests

- Unit: SCC detection, cycle acceptance, measure parsing, rejection
  of unsupported shapes (nested cycles, non-int measure).
- E2E: a mutual pair that verifies; one with a broken measure that
  fails.
- Example under `examples/`.

## Verification

`uv run pytest tests/ -q` green.

