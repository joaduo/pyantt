<!-- project: pyantt -->

# Stage E13 — explicit wrapper types: fixed-width ints, dict, set

# Stage E13 — explicit wrapper types: fixed-width ints, `dict`, `set`

## Context

Decision (§H hybrid): explicit wrapper classes where the constraint
is structural. E12 covered direct annotations (Fraction, str,
bytes); this stage adds the wrappers that carry invariants.

## Syntax

```python
class U8(int): ...          # fixed-width: requires 0 ≤ x < 256
class U64(int): ...
class Map:                  # immutable dict idiom → assoc list
    ...
class Set:                  # → List + decider or Sorted
    ...
```

Fixed-width ints enable Rattle-style overflow reasoning: `U8` values
are bounded `ℤ` (or `native.Fin` if the encoding is cleaner — check
`Fin.antt` in the bundled lib); arithmetic that can overflow needs a
`requires`/`ensures` bound or wraps per the documented semantics —
pick one and document the delta vs Python ints (which never wrap).

`dict` → immutable assoc list `list[tuple[K,V]]` or `Quot/FinMap`
for finite K; `get`/`insert` as contract functions. `set` → `List`
+ decider or `std.Sorted`; `in` tests need element deciders (E2
landed compound `==` — check coverage for element types).

## Implementation notes

- Wrapper recognition in `frontend.py`: `class U8(int)` etc. —
  pyantt-recognized newtype wrappers carrying generated `requires`
  bounds. Mechanism: a small registry of known wrappers OR a
  decorator/`__bounds__` convention — pick the simplest that stays
  Python-faithful (e.g. class-scope `__pa_bounds__ = (0, 256)`).
- `dict`/`set` are bigger: assess whether v1 should be assoc-list
  `Map`/`Set` wrapper classes with contract methods only (no literal
  `{...}` syntax), or defer dict/set entirely — they may not justify
  their complexity now. **Scope decision for the implementing agent:
  land fixed-width ints fully; dict/set only if the assoc-list
  encoding proves cheap, otherwise document as deferred.**
- Contract-AST: bound predicates (`0 ≤ x < 256`) compose with
  existing int ops; `pa.get`/`pa.insert`-style helpers if Map lands.

## Tests

- Unit: wrapper class recognition, bound requires generation,
  rejection of out-of-range construction paths.
- E2E: U8 arithmetic with overflow guard verifying; Map get/insert
  round-trip if included.

## Verification

`uv run pytest tests/ -q` green.

## Status — DONE

**Fixed-width ints: landed.** Mechanism: class-scope
`__pa_bounds__ = (<lo>, <hi>)` (two int literals, `lo < hi`, half-open
range) on `class X(int)` — recognized in `frontend._record_types`
alongside `NamedTuple`/`@dataclass(frozen=True)`, producing a nominal
`bint` `Ty` (`Ty.bounded`; `Ty` gained a `bounds` field, equality is
`(kind, name, module, args, bounds)`).

**Overflow semantics picked**: bounded `ℤ` with bounds as
*verification-level certificates*, never wraparound and never runtime
checks — `native.Fin` was rejected (its record/bound-proof encoding
complicates every arithmetic op). `contracts.bound_clauses` generates
`lo ≤ e`/`e < hi` PROP clauses over the ty shape — direct annotations,
tuple/record components, `Optional` payloads
(`(e ≡ none) ⊎ bound(get_or e dead)`), `list` elements
(`∀ i ∈ [0, len)` over `getor`) — prepended to `requires` per param,
appended to `ensures` for the return; callers discharge them at call
sites like any requires. `X(e)` is `contracts.bounded_literal` — a
no-op narrowing term (literal args range-checked eagerly; symbolic
out-of-range args fail the boundary clauses). `int`↔`bint` convert
freely (`tys_compatible` int-family rule + elementwise
tuple/option/list; `_expect` retypes). A `bint` param counts as the
`decreases=` auto-measure. Verified end-to-end: `add`, saturating add,
`x // 2`, signed `I8` bounds, call-site discharge, `Optional[U8]`,
`list[U8]` literal, `tuple[U8,int]` components, recursion on a `U8`
measure, `for j in range(n)` over a `U8` bound, cross-module wrappers.

**dict/set: deferred** per the plan's scope clause — the assoc-list
encoding (`list[tuple[K,V]]` + contract-method `get`/`insert`,
`Sorted`/decider for `in`) is a feature of comparable size to the
whole bint mechanism and didn't prove cheap. Documented as out of
scope in `docs/subset.md` §3.3 and the `docs/rattle-comparison.md` §9
table.

Tests: 19 unit tests in `tests/test_frontend.py` (recognition, bound
clauses per position, constructor narrowing/range/arity/sort
rejections, nominal equality + `tys_compatible`, auto-measure, render
smoke), 12 e2e tests in `tests/test_e2e.py`, example
`examples/bounded_ints.py` (7 verified functions). Docs: `subset.md`
§1 type table + feature bullet + §3.3 delta bullet + rejected-list
update; `rattle-comparison.md` §1 + §9; `AGENTS.md` conventions +
E13 bullet.

