<!-- project: pyantt -->

# Stage E7 — user-defined records: NamedTuple and frozen dataclass

# Stage E7 — user-defined records: `NamedTuple` and frozen `@dataclass`

## Context

Decision (§7, `expressiveness-decisions.md`): support record-shaped
user types. `typing.NamedTuple` maps onto the existing tuple sort
(cheap first step); `@dataclass(frozen=True)` maps onto AnTT `record`
(fuller surface). `enum`/`match` were explicitly dropped — sum types
with per-variant payloads stay out (escape: `pa.antt`).

## Syntax

```python
from typing import NamedTuple
from dataclasses import dataclass

class Point(NamedTuple):
    x: int
    y: int

@dataclass(frozen=True)
class Account:
    balance: int
    frozen: bool

@pa.contract(ensures=pa.var.result == pa.var.p.x + pa.var.p.y)
def norm(p: Point) -> int:
    return p.x + p.y

@pa.contract(ensures=pa.var.result.balance >= 0)
def credit(acc: Account, amt: int) -> Account:
    return Account(acc.balance + amt, acc.frozen)
```

## Implementation notes

- `frontend.py`: recognize `class X(NamedTuple)` and
  `@dataclass(frozen=True)` class defs at module level; collect field
  names/types into a type registry alongside builtin `Ty`s.
- `NamedTuple` → existing `Ty.tuple(...)`: `p.x` lowers to `proj` at
  the field index; constructor calls lower to tuple literals.
- `@dataclass` → new `Ty.record`/`Sort.RECORD` (or reuse tuple sort
  with named projections — decide by what `backend.py` can emit
  cheapest; AnTT `record` exists, prefer it if projection syntax is
  clean). `p.x` → named projection; `Account(...)` → record literal.
- Contracts: `pa.var.p.x` field access on record/tuple-typed params;
  `pa.var.result.balance` on record returns.
- Reject: non-frozen dataclasses (mutation out of scope), dataclass
  methods/defaults/mutable defaults for v1 (or reject with clear
  error), enums (unchanged rejection).
- `isinstance`, `dataclasses.replace`, `fields()` etc.: reject.

## Tests

- Unit (`test_frontend.py`): both class forms parse; field access in
  body and contract; constructor lowering; rejections.
- E2E (`test_e2e.py`): a contract over a dataclass field that
  verifies; NamedTuple param/return round-trip.
- Example under `examples/`.

## Verification

`uv run pytest tests/ -q` green; `uv run pyantt check` on the new
example.


## Status

Done. `class X(NamedTuple)` maps onto the tuple sort (`Ty.namedtuple` —
`p.x` → `proj`, `X(...)` → `tuple` literal, unpacking works);
`@dataclass(frozen=True)` maps onto a nominal AnTT `record`
(`Ty.record`, `Sort.RECORD` — `p.f` → `attr`, `X(...)` →
`record { … }` literal, `pub record` decls emitted ahead of the spec
abbrevs). The `_record_types` registry carries `Ty | str` (usable vs.
rejection message); field access and constructor calls work in bodies
and contracts; records get a fieldwise `==`/`!=` decider. Rejected:
non-frozen/misconfigured dataclasses, field defaults/`InitVar`,
`isinstance`, `dataclasses.replace`/`fields`, record ordering,
attribute access on non-records. `uv run pytest tests/ -q` green
(383 tests incl. 3 new e2e); `uv run pyantt check examples/records.py`
verifies.
