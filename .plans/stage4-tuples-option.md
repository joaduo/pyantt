# Stage 4 — Tuples and `Optional`

**Status: completed** — commit `a81b5d2` (IR/frontend/backend/tests) +
docs/examples on top; `uv run pytest tests/ -q` green,
`examples/failing_postcondition.py` still rejected.

Plan for agent execution. Read `AGENTS.md`, `.plans/roadmap.md` §Stage 4,
`docs/rattle-comparison.md` §7 first. **Depends on Stage 2** (tuple
unpacking `a, b = f()` needs calls); Stage 1 helps discharge `Option`
case splits.

## Goal

Cheap expressiveness wins, no new proof machinery: `tuple[int, bool, …]`
→ AnTT `×`, `Optional[int]` / `int | None` → `std.Option`.

## Verified facts (already confirmed — do not re-research)

- `×` is AnTT's built-in (non-dependent) product, `infixr 2`, **flat
  n-ary**: `A × B × C` is one triple; literals `(a, b, c)`; projections
  `.0` `.1` `.2`. `ℤ × Bool` needs no imports (`×` is prelude).
- `std.Option` (`from std.Option use Option, none, some, Option-elim,
  get_or, IsSome, IsNone` — verify exact importable names in spike):
  `pub data Option {ℓ} (A : Type ℓ)`, constructors `none`/`some`;
  `Option-elim : Option A → B → (A → B) → B` computes both cases;
  `IsSome`/`IsNone` are `Type`-valued (`⊥`/`Unit` fibers — propositions
  after computation, but see spike 3 before using them in contracts).
- Bool test for `x is None`: `Option-elim x true (λ a. false)` : `Bool`
  (none→true, some→false); `is not None` swaps the branches. `λ a. e`
  is AnTT lambda syntax. This avoids needing a `Dec` instance.
- `≡` works on any type incl. `×` and `Option` — `result == (1, 2)` and
  `result == None` in contracts render as `≡` goals "for free".
- `cond`/`ite` are type-polymorphic — `if` on tuple/option values works.
- `grind`/`grind_qf` case-split on `⊎`/`Option` hypotheses — shallow
  splits verified in spirit; depth is the usual budget concern.
- `std` is already a mount in every generated project — Option costs **no
  new mount**, only `use` imports.

## Spikes (do FIRST — small `.antt` scratch project)

DONE — results (scratch project `/tmp/pyantt-spike4`, bundled antt):

1. `pair : ℤ × Bool`, `(of_nat 3, true)`, `.0`/`.1`/`.2` projections:
   syntax confirmed; `omega (linear)` and `λ i. v` prove projections once
   the function's `unfolding` line is present.
2. `from std.Option use Option, none, some, Option-elim, IsSome, IsNone,
   get_or` resolves (defs live in `mod _` but `pub`). `Option-elim` is
   `unfoldable` — **`unfolding <fn> Option-elim` is required** for any spec
   that must reduce through a body-level `Option-elim` Bool test.
3. `IsSome o`/`IsNone o` elaborate as props and `first_of (omega, grind)`
   discharges them. `IsSome` is `abbrev` (computes on constructors, no
   unfold needed); `IsNone` is `unfoldable` (needs `unfolding IsNone`).
   **Encoding chosen**: contract `is_none`/`pr.is_none` → `e ≡ none`;
   `is_some`/`pr.is_some` → `¬ (e ≡ none)` — plain `≡`, no extra unfolds.
4. `none` polymorphism: `mk_none : ℤ → Option ℤ; mk_none x = none`
   infers `Option ℤ` from the signature; `mk_none x ≡ none` goals also
   infer. Bare `none` still restricted to typed contexts (plan rule).
5. Body-level `==` on tuples/options: only `Discrete`-instance deciders
   (`ℤ_discrete`, `Bool-discrete`, `discrete : Discrete A → Discrete
   (Option A)`) — no `×`-discrete instance found, plumbing is per-type.
   **Decision**: reject body `==`/`!=` on TUPLE/OPTION sorts; `≡` stays
   contract-level; `== None`/`!= None` lower to the `isnone` Bool test.
6. `x is None` in body → `Option-elim (o) true (λ _a. false)` : Bool
   works in `cond`; specs verify under `unfolding f Option-elim`.

## Design

### IR / types (`ir.py`)

- **`Ty` refactor** (the main structural change): `Ty` is currently an
  `Enum` (`INT`/`BOOL`/`FLOAT`). Replace with a frozen dataclass:
  `Ty(kind: str, args: tuple[Ty, ...] = ())` — or keep `Enum` for scalars
  and add parameterized kinds; pick the cleaner option. Requirements:
  - `Ty.INT`, `Ty.BOOL`, `Ty.FLOAT` remain usable as singletons and
    `ty is Ty.INT` comparisons keep working (class attributes pointing at
    shared instances).
  - New kinds: `TUPLE(args…)`, `OPTION(inner)`, (leave room for
    `LIST(inner)` in Stage 6 — add the kind now or then, your call).
  - `.sort` property: scalars as today; `TUPLE`/`OPTION` → new
    `Sort.TUPLE` / `Sort.OPTION` (or a single `Sort.DATA` — decide by
    how error messages read; two sorts give better messages).
- **`Expr.ty: Ty | None = None`** — add an optional type field, populated
  by constructors that know it (`const`, `var`, `result`, `call`,
  `tuple`, `some`/`none`, `proj`, scalar `binop`/`cmp`/`ite`). Needed so
  `tuple[int,bool] == tuple[int,int]` is rejected in the frontend rather
  than as an opaque AnTT type error. `None` for PROP-sorted nodes.
  Frozen dataclass stays hashable (`Ty` must be hashable → frozen
  dataclass works).
- New node kinds:
  - `tuple` — children = element exprs, `sort`/`ty` = TUPLE.
  - `proj` — children = (tuple expr,), `value` = index int, sort/ty =
    element type.
  - `some` / `none` — sort/ty OPTION (inner ty may be `None`/unknown for
    bare `None` — see rules below).
  - `isnone` test — Bool-valued, `value` = `"is_none"`/`"is_not_none"`,
    children = (option expr,).

### Frontend (`frontend.py`)

- `_annotation_ty`: extend beyond `Name`:
  - `ast.Subscript` `tuple[T1, T2, …]` → `Ty.TUPLE`; `tuple[int, ...]`
    (Ellipsis) and `tuple[()]` → reject. Also accept `Tuple[…]`?
    (typing alias — optional; `tuple` suffices v1, note in docs.)
  - `ast.Subscript` `Optional[T]` → `Ty.OPTION(T)`; bare `Optional`
    → reject.
  - `ast.BinOp` `BitOr` in annotation: `T | None` → `Ty.OPTION(T)`;
    `T | U` otherwise → reject ("unions other than `| None` unsupported").
  - `None` alone as annotation (`-> None`) → reject with pointer.
  - `list[…]` → reject "lists land in Stage 6".
- Keep every-parameter-annotated rule; recursive annotation types
  (`tuple[tuple[int,int],bool]`) should just work via recursion —
  verify.

### Body (`body.py`)

- `ast.Tuple` in value position → `tuple` node; all elements same
  sort-check as usual; arity ≥ 2? Python `(x,)` is a 1-tuple — support
  arity ≥ 1 (`(x,)` → `×` of one? AnTT `A × B` needs ≥2 — **reject
  1-tuples** or map to bare value? Reject: "1-tuples unsupported").
- `ast.Subscript` `t[i]` where `t` has TUPLE ty and `i` is an int
  **literal in range** → `proj` node. Non-literal index, out-of-range,
  or subscript on non-tuple → reject. (Python `t[0]`/`t[-1]`: negative
  indices — support `-1` literal → last? v1: reject negatives, document.)
- `a, b = f()` / `a, b = (e1, e2)`: `ast.Assign` with `ast.Tuple`
  target(s), single value → arity match; value must be `call` returning
  TUPLE (Stage 2) or a `tuple` literal; bind each name to `proj call j`.
  Swap `a, b = b, a` works via tuple literal. Nested unpacking
  `(a, (b, c)) = …` → allow if arity/types line up (projections compose)
  or reject — your call, keep it simple.
- `None` literal → `none` node **only where the expected type is
  known**: `return` position (return_ty OPTION), `x: Optional[T] = None`
  (AnnAssign), argument to a call whose param is OPTION (Stage 2),
  element of an annotated tuple? For bare `x = None` → reject "cannot
  infer the Optional type — annotate `x: Optional[T]`". Track expected
  type through `_value_in(node, env, expected_ty=None)` — thread it only
  where cheap (return/annassign/call-args); don't over-engineer.
- `Some(x)` — `ast.Call` to bare `Name 'Some'` (not `pr.*`, not a
  contract fn): special-case **before** generic call rejection → `some`
  node, inner sort must match an OPTION context or be inferable — same
  expected-ty rules as `None`. `Optional.Some`/`typing.Some` don't exist
  in Python — bare `Some` is our extension; document it. (Alternative:
  require `return Some(x)`/`x = Some(v)` only in OPTION contexts.)
- **Implicit `some` wrap**: when expected ty is `OPTION(T)` and the
  produced term has sort of `T` (scalar or TUPLE), wrap in `some` —
  applies to `return`, annotated assigns, call args. Roadmap sanctions
  this for return position; keep it uniform but document it loudly
  (Python would NOT wrap — `-> int | None` returning `5` means `Some 5`
  here; that's the subset's choice, like Rattle's `Option` returns).
- `x is None` / `x is not None` (`ast.Compare` `Is`/`IsNot`): operand
  must have OPTION sort → `isnone` Bool node. `== None`/`!= None` →
  treat as `is`/`is not` (Python semantics) or reject? Prefer mapping
  `== None` → same lowering (it's what users write); `!= None` likewise.
  `is`/`==` between two OPTION values → `cmp ==` → `≡` (fine).
- `isinstance(x, int)` etc. → keep rejected.
- Bool/`and`/`or`/`not`/comparisons: `==`/`!=` on TUPLE/OPTION sorts →
  Bool `cmp` (renders `beq`?? — NO: `beq` is Bool-only. For `×`/`Option`
  equality in *body* Bool position there may be no Bool-valued decider —
  **check spike**: is there `Bool` equality on these types? If not,
  `x == y` on tuples in body → reject "use it in contracts or via `if`
  on `is None`"; `==` stays contract-level (`≡` prop) only. Same for
  `Option`: `x == None` is handled via `is`; `x == some_val` in body →
  likely reject unless a decider exists (`Decide`/`discrete`?). Spike it.)
- Ordering ops on TUPLE/OPTION → reject (as bools do today).

### Contracts (`contracts.py`)

- `ast.Constant None` → `none` node, sort OPTION (ty unknown — fine for
  `≡` rendering; spike 4 decides if `none` needs annotation in `≡`).
- `ast.Tuple` → `tuple` node (elements via `_translate`, must be
  value-sorted).
- `ast.Subscript` `pr.var.t[<int literal or pr expr>]` → `proj` —
  stretch; v1 may reject subscripts in contracts.
- `x is None` / `x == None` in contract position → Bool-test-coerced prop
  (same `Option-elim … ≡ true` shape as float comparisons).
- `pr.is_some(e)` / `pr.is_none(e)` — new `pr.*` calls in
  `_translate_call` → prop via the Bool-test-coerce route (spike 3
  fallback) or `IsSome`/`IsNone` if spike 3 shows they work as props.
- `pr.some(e)` → `some` node for `==` comparisons (`result == pr.some(5)`
  → `f args ≡ some 5`). `pr.none` as attribute → `none` node.
- `_operand_sort`/`_translate_compare`: compare `ty` when both sides
  carry it (catches `tuple[int] == tuple[bool]`); keep sort check as
  floor. `==`/`!=` allowed on TUPLE/OPTION sorts → `≡`/`¬≡`; ordering
  ops reject as today.

### Backend (`backend.py`)

- `_ty(Ty)`: `TUPLE` → `" × ".join(inner)` (n-ary flat — `ℤ × Bool`);
  `OPTION` → `Option <inner>`; record imports: `Option` → `std.Option`.
- New renders: `tuple` → `(e1, e2)`; `proj` → `(e).j` (parenthesize the
  tuple expr); `some` → `some e`; `none` → `none`; `isnone` →
  `Option-elim (e) true (λ _a. false)` / swapped for `is_not_none`.
- `_MODULE_OF` additions → `std.Option`: `Option`, `Option-elim`,
  `some`, `none`, `get_or`, `IsSome`, `IsNone` (only what's emitted).
- Spec telescope/`result` rendering is type-driven already — tuple/option
  params and returns flow through `_ty`.
- `_project_uses_float` analog not needed (std already mounted) — but
  add `_project_uses_option` ONLY if a future mount requires it; today
  `std.Option` rides the existing `std` mount.

### Runtime shim (`__init__.py`)

- `_Symbol` already absorbs `pr.is_some(...)`, `pr.some(...)`, `pr.none`
  attribute access — verify no changes needed (it returns `_Symbol` for
  any attr/call).

## Implementation steps

1. Spikes → record results here.
2. `ir.py`: `Ty` refactor + `Sort.TUPLE`/`OPTION` + `Expr.ty` + new kinds.
3. `frontend.py`: annotation parsing (subscript/BinOp-BitOr/None rules).
4. `body.py`: tuple literal, subscript-proj, unpacking, None/Some,
   implicit-wrap, `is None`.
5. `contracts.py`: None/Tuple/subscript/`is`/`pr.is_some`/`pr.some`.
6. `backend.py`: `_ty`, new node renders, `std.Option` imports.
7. Tests + docs.

## Tests

Unit (`test_frontend.py`):

- Annotations: `tuple[int, bool]` → TUPLE; `Optional[int]`,
  `int | None` → OPTION; `list[int]` → Stage-6 message; `int | str`,
  `tuple[int, ...]`, bare `Optional`, `-> None` → rejected.
- Bodies: `(1, x)` literal; `a, b = f()`/`(e1, e2)` unpack; `t[0]`/`t[1]`
  proj; `t[i]` non-literal → rejected; `return None` in OPTION fn;
  `x = None` bare → rejected; `x: Optional[int] = None` ok; `Some(5)`;
  implicit wrap `return 5` in `-> int | None`; `x is None` /
  `x is not None` / `x == None` nodes.
- Contracts: `result == None`, `pr.is_some(result)`, tuple `==`,
  `tuple[int] == tuple[bool]` rejected.
- Render smoke: `ℤ × Bool`, `Option ℤ`, `some`/`none`/`Option-elim`
  imports present.

E2E (`test_e2e.py`):

- `divmod2(a, b) -> tuple[int, int]` verifying a reasonable contract
  (roadmap exit) — e.g. `ensures=result.0 …`? contracts can't project
  yet → use `ensures` over whole tuple `==` or add contract subscript;
  simplest: `ensures=True` + a second function using `==` on tuples.
- `find(xs…) -> int | None`-style: `def sign(x:int)->int|None: if x>0:
  return 1; if x<0: return -1; return None` with `ensures` using
  `pr.is_none(result)` or `result == pr.none` — pick what verifies;
  `is None` branch in body.
- A knowingly-false tuple/option contract rejected.

## Docs to update

- `docs/subset.md`: types table gains `tuple[…]`/`Optional[…]`/`T | None`;
  document `Some`/`None` surface syntax, implicit-`some` rule, `is None`
  lowering, 1-tuple/negative-index/`list` rejections; semantic deltas
  (implicit wrap diverges from Python — state it).
- `docs/rattle-comparison.md` §7: tuples/`Option` verdicts 🅷 → ✅.
- `AGENTS.md`: conventions — `Ty` is a dataclass now; `Expr.ty`; new
  sorts.
- `.plans/roadmap.md` Stage 4: mark implemented, link.

## Exit criteria

- `def divmod2(a: int, b: int) -> tuple[int, int]` and
  `def find(x: int) -> int | None` verify with reasonable contracts
  (roadmap criterion).
- `uv run pytest tests/ -q` green; `examples/failing_postcondition.py`
  still fails.

## Risks / open questions

- `Ty` refactor touches every `Ty.X`/`is Ty.` site — grep first; keep
  scalar singletons so `is` comparisons survive.
- `none`/`some` need type inference in term position — restrict bare
  `None` to typed contexts (above); if AnTT still leaves `?A` unsolved,
  annotate generated `none`/`some` with the expected `Option T` via a
  typed `let` or explicit type application — spike 4 decides.
- Body-level `==` on tuples/options may have no Bool decider — likely
  restrict to contracts/`is None`; document.
- `pr.is_some` prop encoding (IsSome vs Bool-coerce) — spike 3 decides;
  Bool-coerce is the safe default.
