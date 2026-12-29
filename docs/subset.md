# What PyAnTT can express, verify — and why some true things still fail

This document describes the accepted Python subset, compares it with the
[Rattle](https://github.com/anthropics/rattle) language it borrows its
proof backend from, and explains the layers at which verification can
fail. For setup and CLI usage see [../README.md](../README.md); for the
AnTT integration details see [architecture.md](architecture.md).

## 1. The accepted subset

PyAnTT never executes the analyzed module: it reads the Python AST,
lowers contract-annotated functions to a small verification IR, renders
`.antt` files, and runs `antt check`. Four type families exist:

| Python | AnTT |
|---|---|
| `int` (unbounded) | `ℤ`, the integers as a quotient of `ℕ × ℕ` pairs |
| `class X(int)` with `__pa_bounds__` | `ℤ` + generated `lo ≤ x < hi` boundary clauses |
| `bool` | `Bool` (a datatype, *not* a proposition) |
| `float` | `RattleIeee.Float` (exact IEEE-754 binary64) |
| `fractions.Fraction` | `native.Rat`'s `ℚ` (exact rationals) |
| `str` | `List ℤ` of code points |
| `bytes` | `List ℤ` (element bounds via `requires`, §3.3) |
| `tuple[T, U, …]` (≥2 elements) | flat product `T × U × …` |
| `Optional[T]` / `T \| None` | `std.Option`'s `Option T` |

### Statements and expressions that work

- Module-level `def` (not `async def`, not nested) decorated with
  `@pa.contract(...)` — the decorator call is mandatory.
- Type annotations `-> int` / `-> float` / `-> bool` /
  `-> tuple[int, bool, …]` / `-> Optional[int]` / `-> int | None` /
  `-> Fraction` (`from fractions import Fraction`, or the
  `fractions.Fraction` attribute form after `import fractions`) /
  `-> str` / `-> bytes` on parameters and return; every parameter must
  be annotated. Nesting works (`tuple[tuple[int, int], bool]`,
  `Optional[tuple[int, int]]`, `list[Fraction]`, `Fraction | None`).
- Assignments to plain names: `x = e`, `x: int = e`, `x += e` (and `-=`,
  `*=`, `//=`, `%=`, `**=`).
- `return <expr>` on every path; bare `return` is rejected.
- `raise <exc>` (any exception expression — its value is discarded) is
  allowed in a function returning `T | None` and lowers to `none` — the
  subset keeps only "this path produced no value". `raise` in a
  non-`Optional` return, and inside `for`/`while` bodies, is rejected.
- `if` / `elif` / `else`, including branches that assign different
  variables (environments merge through `cond`). An early-returning
  `if` without `else` — `if c: return …` at the end of a block —
  keeps its returned term: the rest of the enclosing block is the
  implicit else, so `if a: (if b: return 1) … return 3` compiles to
  `ite a (ite b 1 3) …`, and a path that still falls off the end of
  the function is the usual `missing return` error.
- `match` on a `list[T]` subject with `[]` / `[x, …]` /
  `[x, …, *rest]` / `_`/`name` sequence patterns — the structural
  list-destructuring surface (see its own section below).
- **List slicing** `xs[a:b]` / `xs[:b]` / `xs[a:]` / `xs[:]` on
  `list[T]`/`str`/`bytes` — the `take`/`drop` split primitives (see the
  slicing section below). Steps (`xs[a:b:s]`) and negative *literal*
  bounds (`xs[-1:]`) are rejected; plain indexing `xs[i]` stays a
  contract-only proposition.
- `pass`, docstrings.
- `xs.append(e)` as a statement — sugar for `xs = xs + [e]` (the only
  method-call surface; `extend`/item-assignment/`pop` don't exist).
  Inside a `for x in xs` body it lands on the accumulator spine below.
- `assert <expr>` (optionally `assert <expr>, <msg>` — the message is
  ignored): each assert becomes a generated proof obligation `f_assert_i`
  telescoped over the parameters, the `requires` clauses, and the `ite`
  path conditions in scope at that program point — `antt check` fails if
  the condition is not provable there.
- Bare calls `abs(x)`, `min(e…)`, `max(e…)` in bodies (positional args
  only): `abs` → `ite (0 ≤ x) x (-x)`; `min`/`max` fold n-ary calls
  left-to-right into `ite` chains reproducing Python's strict-comparison
  order (so NaN asymmetry matches). Constant arguments fold at compile
  time; int/float mixing follows the usual promotion rules.
- Calls to other `@pa.contract` functions in the **checked package** —
  `g(a, b + 1)` in the same module, `helper.g(x)` after `import helper`,
  `g(x)` after `from helper import g`, `sub.mod.g(x)` across
  subpackages (relative `from .`/`from ..` imports included), nested
  `g(h(x))`, in conditions and ternaries. The callee's signature fixes
  the arity and sorts; the caller's spec discharges each callee
  `requires` clause (instantiated at the call arguments) as a subgoal
  and takes the callee's `ensures` as facts about the call term.
  Inside an `if`/`match` arm the discharge gets the enclosing path
  conditions as premises (`P → requires`) and the `ensures` fact holds
  under the same implication — so branch-local facts (e.g. a flag the
  branch test just proved) reach the callee's `requires` proof.
  Forward references are fine — definitions may come in any order, and
  in any module of the package (`pyantt check pkg/` checks a whole
  directory; file arguments contribute their parent directory as the
  checked root, so `check pkg/app.py` still sees `pkg/`'s modules).
  The same import machinery covers record classes and `@pa.spec`
  names — `from core import Point` in an annotation or
  `requires=specs.nonneg(pa.var.x)` resolve across modules. Imports
  that don't resolve inside the checked root are only rejected when a
  body or contract *uses* the bound name (`import os` alone is fine);
  `from m import *`, calling a module object, calls to non-contract
  functions, and circular imports are rejected.
- Expressions: int arithmetic `+ - * // % **`, unary `-`/`+`, comparisons
  `< <= > >= == !=` (including chained `a < b < c`), `and`/`or`/`not` on
  bools, `&`/`|` on bools, ternary `x if c else y`, int literals used as
  conditions (`if x:` means `x != 0`). `==`/`!=` between two tuple
  values decides componentwise (`&&` of element tests); between two
  `Optional`s it short-circuits `none == none` and compares payloads
  via `get_or` with a dead default — payload type must itself have a
  decider (`Optional[list[int]] == …` stays rejected). Lists still
  have no decider (element-wise equality is a proposition, §3.1).
- `**` only with a **non-negative integer literal** exponent
  (`x ** 2` → `x ^ 2`, since AnTT's `^` takes a `ℕ`). Literal bases fold.
- **Floats** map to `RattleIeee.Float` — a vendored IEEE-754 binary64
  model, so Python `float` semantics are *exact*, not approximated:
  - `float` literals emit `of_bits binary64 <bits>` with the bits Python
    itself computed (`struct.pack`); `0.1 + 0.2 != 0.3` verifies.
  - `+ - * /` and unary `-` on floats → `Arithmetic.{add,sub,mul,div}`,
    `neg`; comparisons → `Compare.{lt,le,eq,ne}` (Bool-valued).
  - Int **literals** promote in float contexts (`x * 2`); int
    *expressions* mixed with floats are rejected.
  - `**`, `//`, `%` on floats are rejected (`pow` isn't correctly
    rounded; `fmod`/floor ≠ IEEE `rem`).
  - `if x:` on a float means `x != 0.0` (IEEE truthiness: `nan` is
    truthy, `-0.0` is falsy — both match Python).
- **Tuples**: literals `(e1, e2, …)` (≥2 elements — Python 1-tuples are
  rejected), subscripts `t[<non-negative int literal>]` → `.j`
  projection, and unpacking `a, b = f()` / `a, b = (e1, e2)` (arity and
  types must line up; nested patterns are not unpacked).
- **`Optional` / `None`**: `return None`, `x: Optional[int] = None`,
  and `None` as a call argument lower to `none`; `Some(e)` (a subset
  extension — no Python analogue) and **implicit wrapping** lower to
  `some e`: in a `-> T | None` context a bare `T` value wraps
  (`return 5` means `some 5`). `x is None` / `x is not None` (and the
  `== None` / `!= None` spellings) are Bool tests via `Option-elim`;
  `if x is None:` works. Bare `x = None` with no annotation is
  rejected — the `Option` element type cannot be inferred.
- **User-defined records**: module-level `class Point(NamedTuple)`
  and `@dataclass(frozen=True)` class definitions become usable types
  for annotations (they may nest inside `tuple`/`Optional`/`list` and
  each other, in declaration order).
  - A `NamedTuple` *is* its tuple type: `Point` ≡ `tuple[int, int]`,
    `p.x` lowers to the `.0` projection at the field's index,
    `Point(a, b)` lowers to a tuple literal, and `x, y = p` unpacks.
  - A frozen `@dataclass` is a nominal AnTT `record`: `p.balance` is a
    named projection, `Account(v, f=True)` (positional or keyword
    fields — all required, no `*args`/`**kwargs`) is a `record { … }`
    literal, and `==`/`!=` decide fieldwise like the tuple decider.
    Two records with identical fields are still different types —
    `Point` never satisfies an `Account` parameter.
  - Fields must be plain `name: T` annotations — no defaults, no
    `InitVar` (`ClassVar`s are ignored). `@dataclass` must carry a
    literal `frozen=True`; every other keyword is rejected.
    `isinstance`, `dataclasses.replace`/`fields`/…, methods,
    `match`/`enum` sum types stay out of scope.
- **Bounded-int wrappers**: a module-level
  `class U8(int): __pa_bounds__ = (0, 256)` is a usable annotation —
  a nominal fixed-width *newtype* whose values are still `ℤ` but whose
  half-open range `lo ≤ x < hi` (two **int literals**, `lo < hi`;
  negative `lo` is fine) surfaces as generated boundary clauses:
  parameters gain `lo ≤ x`/`x < hi` `requires`, a `-> X` return gains
  the matching `ensures`, and every caller discharges them per
  argument. Nested positions contribute accessor-level clauses —
  `tuple[X, …]` components, `Optional[X]` payloads
  (`(x ≡ none) ⊎ …`), `list[X]` elements (a `∀ i ∈ [0, len)` bound —
  statable like `all(…)` requires; goals that need to *use* it go to
  the manual channel, see §3.2). `X(e)` narrows an int term to the
  wrapper — a no-op at runtime (the bound is *verified* at boundaries,
  never checked); a literal must already be in range
  (`U8(300)` is a compile error). `int` and `X` interconvert freely —
  arithmetic on a wrapper is plain int arithmetic (`x + 1 : int`),
  so `x: U8 = x + 1` re-wraps. A `ℤ`-sorted param doubles as the
  default `decreases=` measure, so `countdown(n: U8)` recurses without
  one. Naming an `int` subclass **without** `__pa_bounds__` in an
  annotation is rejected.
- **`fractions.Fraction`**: `+ - * /`, unary `-`, comparisons
  (`== != < <= > >=`), `abs`/`min`/`max`, and `**` with an **int
  literal** exponent (`x ** 2` → `rpow x 2`; `x ** -1` → `1 / x`,
  total — see §3.3). `int` operands promote exactly via `of_int`
  (`x * 2`, `x + 1`). `Fraction(n, d)` literals emit `fraction n d`
  with the sign on the numerator, `Fraction(x)` on an int promotes,
  on a `Fraction` is the identity, and `Fraction()` is `0`.
  `q.numerator`/`q.denominator`
  read `num`/`of_nat (den …)` as `int`s (lowest-terms — §3.3). `//`,
  `%`, mixing with `float` (in either direction, either sort of
  expression), and non-literal `**` exponents are rejected. In
  contracts the same ops lower to `radd`/`rsub`/`rmul`/`rdiv`,
  `≡`/`rlt`/`rle` props and `reqb`/`rltb`/`rleb` Bool tests. `ensures`
  conjuncts over `ℚ` (`==`, `!=`, `<`, `<=`, …) are discharged by the
  rational solver channel (§3.2) — the `first_of` cascade itself can't
  read `rle`/`rlt` props, so anything the ℚ channel doesn't close
  (nonlinear products of two non-constant terms, disjunctions, `→`
  premises) still needs `tactics=` naming the `r`-prefixed
  `native.Rat` lemmas (`rle_refl`, `rle_trans`, `radd_comm`,
  `radd_mono`, `rmul_nonneg`, `rlt_add_one`, …; e.g.
  `tactics=pa.tactics("search rle_trans")` for a chain).
- **`str` and `bytes`**: literals lower to code-point lists
  (`"ab"` → `[97, 98]` — `List ℤ`, `'a'` is `97`); `+` concatenates
  (`s + t` → `s ++ t`), `pa.len(v.s)` / `len(s)` is the code-point
  count, `v.s[i]` in contracts is `get_elem?` (an `Option` of the
  code point), `for c in s` iterates code points (`c` is an `int`),
  and `all(0 <= b and b <= 255 for b in v.data)` states byte bounds.
  `s == t`/`s != t` in *contracts* is `≡`; in bodies it's rejected
  like all list equality (no `Bool` decider). Everything else is out
  of scope: `str`/`bytes` methods (`upper`, `split`, …),
  indexing in bodies, `chr`/`ord`, f-strings, `in` tests, and
  `str`/`bytes` concat with `list[int]`. Slicing works — `s[:k]`,
  `s[k:]` give code-point `take`/`drop`, still `str`-typed.

### Floats: semantic deltas

| Python | IEEE/RattleIeee | Verdict |
|---|---|---|
| `+ - * /` | same ops, ties-to-even | **exact** |
| overflow `1e308*10` | `inf` | same (Python gives `inf`) |
| `1.0/0.0` | `inf`/`nan` | **differs**: Python raises — guard with `requires=...y != 0.0` |
| `x ** y` float | — | rejected |
| `math.*`, `float.hex` etc. | — | rejected |
| NaN payloads | canonical `nan` | `nan != nan` holds in both |

Two consequences worth internalizing: `result == x` is **false for NaN**
(IEEE `==`, same as Python), and tiny products can underflow to `0.0`, so
`x > 0.0 → x * 0.5 > 0.0` is *not* a theorem — contracts the model
rejects may be genuinely false, not just unprovable.

### Contracts

```python
v = pa.var  # optional alias, module level, before the def

@pa.contract(
    pa.requires(v.x >= 0, v.y >= 0),  # clause calls: positional, first
    ensures=v.result >= v.x and v.result >= v.y,
)
```

- `requires` / `ensures` are AST-interpreted formulas, never evaluated.
  `and`/`or`/`not` are logical connectives (`×` / `⊎` / `¬`), *not*
  Python truthiness; `True`/`False` fold away. Bitwise `|`/`&`/`^` are
  rejected — between propositions use `or`/`and` (rewrite `a ^ b` as
  `(a and not b) or (not a and b)`); on ints they have no model (ℤ is
  unbounded).
- Variables live under `pa.var`: `pa.var.<param>` names a parameter,
  `pa.var.result` the return value. `v = pa.var` at module level (before
  the `def`) aliases the namespace to `v.<name>`. This keeps `pa.*` free
  for contract combinators: `pa.old(e)` (the pre-state — identical to
  `e`: parameters are immutable), `pa.all(...)` / `pa.any(...)` n-ary
  `×` / `⊎`. A parameter may be named `old`/`all`/`any`/`var` (reachable
  as `pa.var.<name>`); `result` is reserved.
- **Multiple clauses**: `requires=`/`ensures=` kwargs take one clause (or
  a tuple/list of them); positional `pa.requires(e1, e2, ...)` /
  `pa.ensures(e1, e2, ...)` calls each contribute clauses (Python
  requires positional args before kwargs). Requires clauses become
  separate spec hypotheses; ensures clauses conjoin with `×`.
- Comparisons produce propositions; a bare `bool` expression coerces via
  `b ≡ true`. `pa.var.result` is forbidden in `requires`.
- **Tuples and options in contracts**: `v.t[<int literal>]` projects a
  tuple parameter/result (`v.result[0]`); tuple literals and `==`/`!=`
  on tuples compare componentwise via `≡`. `v.o == None`,
  `v.o is None`, `pa.is_none(v.o)` all mean `o ≡ none`;
  `pa.is_some(v.o)` / `v.o is not None` mean `¬ (o ≡ none)`. `pa.some(e)`
  builds an `Option` for comparisons (`v.result == pa.some(5)`).
  Ordering ops (`<`, `<=`, …) on tuples/options stay rejected.
- **Records in contracts**: field access chains through `pa.var` —
  `v.p.x` (a `NamedTuple` field, `proj` under the hood) and
  `v.a.balance` (a frozen-dataclass field, a named projection).
  Constructor calls are record/tuple literals: `v.result ==
  Account(0, True)` or `v.p == Point(1, 2)`; fields may be given
  positionally or by keyword, in declaration order. `==`/`!=` compare
  `≡`; ordering ops are rejected.
- **Lists in contracts**: parameters/results may be `list[T]`.
  `pa.len(v.xs)` is `of_nat (length xs)` — an `int`. `v.xs[i]` (any
  `int` index expression) is `get_elem? xs (up i)` — an `Option`, so
  `v.xs[0] == 5` compares `Option`-wise: the plain side is implicitly
  `some`-wrapped, matching `pa.some(5)`. List literals in contracts
  (`v.result == [1, 2]`) work element-type-checked. Slicing works too:
  `v.xs[:b]`/`v.xs[a:]`/`v.xs[a:b]` lower to `take`/`drop` like the
  body form, `v.xs[:b] == v.ys[:b]` states prefix equality. Ordering
  ops on
  lists stay rejected; bounded element quantification is `all(...)`
  with a generator expression (next bullet).
- **Bounded quantification — `all(<prop> for <i> in <domain>)`**: a
  generator expression as the single argument to `all`/`pa.all` lowers
  to the dependent product `(i : ℤ) → (lo ≤ i) → (i < hi) → P`.
  Domains: `pa.range(hi)` / `pa.range(lo, hi)` (1–2 `int` bounds, no
  step — the bound `i` is an `int` on the index domain) or `for x in
  v.xs` element form, which desugars to `pa.range(0, pa.len(v.xs))`
  with `x` bound to the `get_or` *payload* of `v.xs` at index `i` —
  so `all(v.x >= 0 for v.x in v.xs)` means "every element ≥ 0", no
  `Option` in sight. The element form's target accepts `x` or
  `v.x` (and `v` alias) interchangeably. Under a bound index `i`,
  `v.xs[i]` reads the element payload too (`get_or`, INT-sorted) —
  *not* `get_elem?` — so `v.xs[i] == 5` is a plain `int` comparison,
  unlike the un-bound `v.xs[i]` which stays `Option`-sorted.
  Bound-index subscripts extend to literal offsets — `v.xs[i + 1]`,
  `v.xs[i - 1]`, `v.xs[1 + i]` — which read the `get_or` payload at the
  offset index, so `all(v.xs[i] <= v.xs[i + 1] for i in
  pa.range(pa.len(v.xs) - 1))` states adjacent-pair sortedness.
  Offsets are literal `int` constants only: any other index shape
  mentioning a bound name (`v.xs[i * 2]`, `v.xs[i + v.j]`) is rejected.
  The
  binder must be a fresh name (no shadowing params or `result`), and
  `for` clauses are single (`for i in … for j in …` is rejected);
  nested `all` genexps work. Restrictions: no `if` clauses, no
  `async`, the body must be a proposition, and `any(...)` genexps are
  rejected (no existentials). The tactics intro the pi-binders, so
  linear goals under the bound index close via `omega`; same-list
  element facts close via `elements`. The quantified `result[i]`
  pattern over `++`-built lists verifies when the loop's `en` fact
  reduces the helper (`v.result[i] == v.xs[i]` on `out += [x]`
  clones); element-dependent builders (`out += [x * x]` — the shadow
  `E` functions) stay beyond the cascade and go to the manual channel
  (`?` holes, `tactics=`, `@pa.lemma`, `pa.antt` — the generated
  `E_nonneg`/`E_length` decls described above carry the induction; the spec only
  has to apply them). See `examples/bounded_forall.py`.
- **`pa.abs` / `pa.min` / `pa.max` in contracts**: same lowering as the
  bare builtins in bodies — `ite` chains on `ℤ` or `RattleIeee.Float`
  (n-ary `pa.min`/`pa.max` fold left-to-right). Note `pa.abs(v.x)` on a
  float is a `cond` term: goals phrased as `v.result == pa.abs(v.x)`
  still fail at NaN, since IEEE `eq` isn't reflexive (§3.3).
- **`pa.sum(v.xs)` in contracts** names the element sum of a
  `list`-typed contract operand: `list[int]` (and the other
  `int`-element listlikes — `bint`, `str`, `bytes`) lowers to
  `foldr (λ x a. x + a) 𝟘 xs` as a plain `int`; `list[Fraction]`
  lowers to `foldl (λ a x. radd a x) (of_int 𝟘) xs` at `ℚ`. Other
  element sorts and non-list operands are rejected. The point of the
  primitive is naming a *loop-computed* aggregate:
  `ensures=v.result == pa.sum(v.xs)` over a `for`-accumulator
  (`s += x`, `s = s + x`) verifies on the default cascade — the spec
  proof automatically binds the accumulator's `E`-shadow/`F`-fold
  `≡ foldr`/`≡ foldl` characterization as `en` facts, so no `tactics=`
  is needed and no generated decl name is required. `pa.sum` is a
  contract primitive only — it is not a body expression, and unlike
  Python's builtin `sum` it takes no `start` argument.
- **External `.antt` declarations**: `pa.antt(path, decl)(args…)` is the
  escape hatch for hand-written AnTT — it emits `decl args…` verbatim as
  a proposition in requires/ensures position
  (`pa.antt("specs/src/root.antt", "root_spec")(v.x, v.result)`). `path`
  and `decl` must be string literals; `path` is relative to the checked
  file and must sit under the `"src"` dir of an AnTT library (the
  nearest ancestor `antt-project.json` governs it — an error if none
  exists). The library is mounted into the generated project under its
  declared `"name"`; the file maps to the module `<name>.<dirs>.<stem>`
  (`src/root.antt` → `<name>.root`) and the backend emits the matching
  `from <module> use <decl>` import. `pa.antt(path, decl, as_="name")`
  renames that import (`from <module> use decl as name`): the
  application, the `use` line and the `unfolding` entry all see the
  alias — how a decl name that would collide (another mounted
  library's decl, or a generated `<fn>`/`<fn>_spec`) gets a distinct
  scope name. Requirements on the referenced
  file: its library needs a `Lib.antt` `pub mod` chain reaching the
  module, its own `mounts` for anything it imports (mounts are *not*
  inherited from the consumer), and referenced decls must be
  `unfoldable pub` — the generated spec names them on its `unfolding`
  line so the tactics can open them (naming one again through
  `unfolds=`, bare or mount-qualified, is a no-op — not a second
  `unfolding` entry, which `antt` rejects as "named twice"). List
  *shape* vocabulary (`List`, `[]`, `◌∷◌`, `◌++◌`, `foldr`, `foldl`)
  comes from `std.List`, but list *counting/indexing* vocabulary —
  `length`, `get_elem?`, `take`, `drop`, `set`, `lengths`, `elements`,
  `get_or` — must come from `native.List`: those count in
  `Prim.Native.Nat.ℕ`, the sort the generated `of_nat`/`up` bridges
  produce and consume, where `std.List`'s same-named functions return
  `std.Nat.ℕ` and `of_nat` rejects them (`TypeMismatch: expected type
  ℕ, but this has type std.Nat.ℕ` inside the library — both sorts
  print as `ℕ`); `native.Bridge`'s `to_ℕ`/`from_ℕ` convert when a
  `std` lemma is needed anyway. When the library mounts the
  bundled library by a relative path that doesn't exist in its
  directory (`"std": "lib"`, `"native": "lib/native"`), the backend
  creates the mount as a symlink into the resolved AnTT home — no
  committed symlinks or user paths needed; a mount that resolves
  nowhere is a `PyanttError` naming the convention. A decl the file
  doesn't export is
  only caught by `antt check` (the generated `use` import fails to
  resolve). See `examples/external_antt.py` + `examples/specs/` for a
  working library skeleton.
- **Named spec libraries — `@pa.spec`**: a `@pa.spec` function's body is
  parsed with the contract grammar (a single `return <proposition>` —
  optional docstring, typed parameters, no return annotation) and
  emitted as `abbrev pub <name> : <param tys> → Type 0`. Contracts and
  other specs apply it as a plain call: `requires=nonneg(pa.var.x)`.
  `pa.var.result` is *not* in scope inside a spec body — the value under
  test must be an explicit parameter. `name=` renames the emitted
  proposition. Specs may call other specs (dag only — recursion/cycles
  are rejected), and may be defined after their use sites. Specs apply
  across modules the same way functions do — `from specs import nonneg`
  or `specs.nonneg(…)` after `import specs`.
- **Lemmas — `@pa.lemma`**: a `@pa.spec` whose statement is also proven:
  the backend emits the abbrev plus a `pub <name>_proof` decl discharged
  by the default cascade, and registers that proof as an *always-on*
  tactic entry in every generated proof of the module (function specs,
  callee `let` subgoals, loop-helper and recursion proofs). This is the
  payoff mechanism for goals the cascade can't close alone — e.g.
  `x*x*x*x ≥ 0` is refused by `omega`/`grind` until `sq_nonneg(x): x*x
  ≥ 0` is declared as a lemma, which `grind` then instantiates at
  `x*x`. `proof="file.antt#decl"` registers an *existing* external
  declaration instead of generating a proof (the file is mounted like a
  `pa.antt` reference). A lemma sees only earlier-registered lemmas in
  its own proof. **List-typed params** get spine-induction scaffolding:
  `name_proof` splits its first `list` param into `[]`/`(x ∷ rest)`
  clauses and the step's cascade lists the recursive call
  `name_proof rest …` as an entry — for `all(...)`/`forall`-bodied
  lemmas the IH is omitted (grind would instantiate the ∀-prop
  unboundedly; pointwise element props close per clause anyway).
- **Tactic override — `tactics=`**: `@pa.contract(tactics=pa.tactics(
  "omega (linear)", "grind (linear, my_lemma_proof)"))` (or a plain
  string) replaces the `first_of` argument list of that function's spec
  proof verbatim — no hidden fallback to the default cascade. Bundled
  ruleset/lemma names it mentions (`linear`, `division`, …) are
  imported automatically; module lemmas can be named directly
  (`<name>_proof`). Not supported on recursive functions (generated IH
  entries must stay in the tactic list).
  `tactics=pa.tactics(term="<proof>")` instead emits the text as the
  whole proof expression — `first_of` admits tactic calls only, so a
  raw proof term (a `subst`-chain over `≡`, a `let`-script) needs this
  form. Names inside it are scanned and imported the same way
  (including infix operators like `∙`).
  See `examples/spec_library.py` for all three in one file.
- **Unfolding extension — `unfolds=`**: `@pa.contract(unfolds=
  pa.unfolds("native.Rat.computes", "my_lemma"))` (or a plain
  whitespace/comma-separated string) appends declaration names to the
  function's spec `unfolding` lines — how Python names an unfoldable
  the generator doesn't collect (the bundled libs' `computes` marker
  decls open their whole unfold set). Names are emitted verbatim: a
  dotted `lib.mod.decl` resolves through the mounts; a bare name known
  to the backend's name tables (`radd_mono` & co.) gets its `use`
  import automatically, anything else must already be in scope in the
  generated module. Pairs with `tactics=` — a hand-written term proof
  that needs `≡`-congruence under `computes`-level unfolding can name
  it here.

### `for i in range(…)` loops

Bounded `for` loops verify *without* user-supplied invariants: each loop
lowers to a generated recursive helper on native-`ℕ` fuel `up (b - a)`
(the saturating `ℤ → ℕ` map — a negative/empty range clamps to zero
iterations), whose spec is a proved affine invariant. Two statement
shapes inside the body are recognized:

- **Accumulators** — `a += e`, `a -= e`, `a = a ± e` where `e` mentions
  only variables *not* assigned in the loop (captured as constants;
  literals, params, calls to contract functions all fine).
- **Recomputed variables** — `x = E` where `E` is affine in `i`, caps
  and accumulators (`x = i`, `x = 2 * i + n`, `x = s` after `s += …`).
  These get the closed form `E(i_last)`, guarded so an empty range keeps
  the pre-loop value.

Everything else is rejected at the `for` with a named reason:
`break`/`continue`/`return`/`else`, nested loops, `if`-conditional
updates, `i`-dependent increments (`s += i` — the closed form is
quadratic), coupled accumulators (`s += y` where `y` is loop-carried),
geometric updates (`x *= k`), tuple/subscript targets, non-literal or
non-positive steps, and any bound that isn't `int`. `while` loops need
explicit user annotations — an invariant and a termination measure on
`@pa.contract` (next sections).

Semantic deltas vs Python:

- The loop variable is **scoped to the loop**: reading `i` after the
  `for` is an error (Python would leak the last value).
- A name bound **only** inside the loop does not escape: using it later
  reports "may be unbound" (Python would leave it bound iff the range
  was nonempty).
- `range(a, b, s)` with `s > 1` counts `⌈(b − a)/s⌉` iterations via
  AnTT's Euclidean `//` — for negative `b - a` this diverges from
  Python's `range` arithmetic before clamping; only the iteration count
  is affected, and `⌈(b − a)/s⌉` bounds it correctly on the
  `b − a ≤ 0` branch that clamps anyway.
- An `if` statement inside a loop is allowed only when it assigns
  nothing (a pure `if` is a no-op for the value analysis).

### `for x in xs` — iteration over lists

`for x in xs` (any `list[T]`-typed expression as the source; tuple
targets `for a, b in pairs` unpack each element) also verifies without
invariants: the loop lowers to a generated helper recursing on the list
spine — `L [] c a = a`, `L (x ∷ rest) c a = L rest c step` — whose
clause-style spec is a proved per-accumulator invariant. The same two
statement shapes are recognized:

- **Accumulators** — `a += e` / `a -= e` (`int`) and `a += [e]` /
  `a = a + ys` / `a.append(e)` (`list` — `append` is `+ [e]`). An
  element-free `int` delta gets the closed
  form `a + of_nat (length xs) · d`; an element-dependent delta `d(x)`
  gets a generated *shadow function* `E` — itself a spine recursion
  accumulating `d` per element — and the spec says `a_final ≡ a₀ + E xs`
  (resp. `a₀ ++ E xs` for lists). The special case `a += [x]` /
  `a.append(x)` (a delta
  literally equal to the element singleton) needs no shadow: the
  invariant is `a_final ≡ a₀ ++ xs` directly.
  An `if` statement inside the body may **guard appends**: `if p(x):
  a.append(e)` / `else:`-branches contribute `ite`-guarded deltas
  `ite p [e] []` — filtered accumulation. Guards that assign anything
  else stay rejected.
- **Shadow induction scaffolding** — every shadow `E` is emitted
  with extra decls proved by the same spine recursion as the
  loop spec (and `?`-holed under `emit --holes` for the manual
  channel): `E_fold`, the `foldr` characterization
  `E ys c… ≡ foldr (λ x a. d ⊕ a) e₀ ys`, and a conditional property
  lemma — `E_nonneg` for `int` accs
  (`(∀x. 𝟘 ≤ d(x)) → 𝟘 ≤ E ys c…`) resp. `E_length` for list accs
  (`(∀x. len d(x) ≡ 𝟙) → len (E ys c…) ≡ len ys`). List-acc shadows
  additionally get `E_lenle`, the proved unconditional bound
  `len (E ys c…) ≤ len ys` when the delta appends at most one
  element (`ite`-guarded singletons qualify); and, only under
  `emit --holes`, `E_elems` — the `∀`-pointwise goal
  `∀ i < len (E ys c…). i's element satisfies its filter guard` —
  emitted as a `?` clause proof because the cascade cannot prove a
  `∀`-headed spine induction (nothing instantiates its `∀`-typed IH).
  When a loop's list shadows are *complementary* — their `ite` guards
  partition every element (a `p`/`not p` pair, or an exhaustive
  three-way split) — the family gets one proved `<fn>_lensum` decl:
  `Σ len E_j ys ≡ len ys`. The owner function's spec proof also
  receives these as `let`-bound facts automatically: at every
  `loopcall` site, `E_length`/`E_lenle`/`lensum` applications are
  injected as `enK` lets after the helper's `en` let, so `len`-shaped
  ensures close without `tactics=`. Facts the cascade still
  cannot reach — `𝟘 ≤ E xs`, `∀i<len(E xs). …`, "a filter of a
  sorted list is sorted" — are thereby a `tactics=` application
  away: name the premise
  (typically a `@pa.lemma`) and list `E_nonneg xs <premise>` /
  `ap length en1, E_length xs (λ x. refl)` in the spec's tactic list.
  See `examples/list_element_facts.py`.
- **Generated-name stability** — the loop helper `L`, each shadow
  `E`, and the aux decls are named from *source* identifiers, so a
  `tactics=` string, a `pa.antt` external file, or a `--holes` fill
  can name them across emits: `L` is `<fn>_loop_<elem-var>`
  (`tally_loop_i`), each `E` is `<fn>_<acc>` (`sumsq_s`; an
  anonymous comprehension accumulator takes the element variable
  name), and the auxiliaries are `<E>_fold`, `<E>_nonneg`,
  `<E>_length`, `<E>_lenle`, `<E>_elems`, `<fn>_lensum`.
  Collisions append `_1`, `_2`, … in emission order (three
  comprehensions over the same variable `y` give
  `partition_sort_y`, `partition_sort_y_1`, `partition_sort_y_2`,
  and their helpers `partition_sort_loop_y`, `…_y_1`, `…_y_2`).
- **Recomputed variables** — `x = E` where `E` mentions only caps and
  accumulators, resolved like the `range` case: the value after the
  last iteration, guarded so an empty list keeps the pre-loop value.
- **General folds** — an accumulator update `a = σ` that reads `a`
  itself without fitting the affine `a ⊕ d` spine — `m = min(m, x)`,
  `p *= x`, `out = insert(x, out)` (a contract call), `out = [x] + out`
  (a prepend) — is a *fold accumulator*: the helper still steps
  `a ↦ σ` per element, and a generated *fold function* `F`
  (`F [] c… a = a`, `F (x ∷ rest) c… a = F rest c… σ`) names the
  folded result. The spec's per-acc invariant is `L xs c… a….j ≡
  F xs c… a_j` — provable by construction since `L` and `F` step by
  the same σ — so `result` reads as `F xs …` to the cascade.
  Two generated decls make `F` usable: `F` itself (callable from a
  `tactics=` string or a `@pa.lemma`) and `F_fold_char`, the
  clause-proved `foldl` characterization
  `F ys c… a ≡ foldl (λ a x. σ) a ys`.
  σ may be *any* expression over the element, captured variables and
  the accumulator itself — `ite`s, calls, nested arithmetic — but it
  may read **only its own** accumulator: an update reading another
  loop-carried variable stays rejected as coupled, and an update
  changing the acc's type is rejected. Properties *of* the fold
  (`𝟘 ≤ F xs`, `len (F xs) ≡ len xs`, sortedness) are **not**
  synthesized — unlike `E`-shadow accs there is no `F_length`/`F_nonneg`
  scaffold — so an ensures over a fold result needs the manual channel
  (`tactics=` with a `@pa.lemma` induction, or `--holes`). The affine
  fast path is unchanged: `a += x` still gets `E` shadows and the
  closed/pointwise specs, which are strictly more informative.
- **Generated-name stability for folds** — `F` is named
  `<fn>_<acc>_fold` and its characterization `<fn>_<acc>_fold_char`
  (same collision-suffix rule as the shadow names).

A single-generator list comprehension `[f(x) for x in xs]` —
optionally with `if p(x)` filters (multiple `if`s conjoin) — desugars
to exactly this loop shape: a fresh accumulator `[]`, `for x in xs`,
`acc.append(f(x))` under the filters. Set and dict comprehensions,
comprehensions over `range(…)` or any non-list source, and
multi-`for` comprehensions are rejected; the comprehension variable is
scoped to the comprehension, Python-style.

Rejections mirror `range` loops: `break`/`continue`/`return`/`else`,
nested loops, `if`-conditional updates that aren't append-only,
coupled accumulators (any update — affine or fold — reading another
loop-carried variable, including `a.append(e)` where `e` does), and
non-plain targets
(`for xs[0]`, `for (x, y)` nested deeper than one tuple level). The
loop variable and tuple-element binders are scoped to the loop.

Semantic deltas vs Python:

- Lists are **immutable values**: `xs + ys` builds the concatenation;
  `xs.append(e)` is the only method call and desugars to
  `xs = xs + [e]` — `extend`/item-assignment/`pop` have no surface, and
  `xs[i]` in a *body* is rejected — "indexing a list is a proposition"
  (out-of-bounds indexing has no answer); use `for x in xs` instead.
  `xs[i]` in *contracts* is `get_elem?`, an `Option` (see above).
  Slicing `xs[a:b]` is the exception — every bound has a total answer,
  so it works in bodies and contracts alike (see the next section).
- `len(xs)` is allowed on `list` arguments (and tuples); `+` on lists
  is concatenation, on `int`s addition — the sort is fixed by operand
  types, never mixed.
- `==`/`!=` on two list values in a *body* is rejected (no Bool
  decider — unlike tuples/Options, element-wise equality is a
  proposition, not a `Bool` term); contract `==` is `≡`.
- `bool` elements and nested `list[list[…]]`/`tuple`/`Optional`
  elements follow the same type rules as their scalar versions.

### `match` — list destructuring

`match xs:` where `xs` is a `list[T]` is the head/tail destructuring
surface (needs Python ≥ 3.10 — `match` statements only):

```python
match xs:
    case []:
        return 0
    case [h, *t]:
        return 1 + count_down(t)
    case _:
        return 0
```

- **Patterns**: `[]`, `[x₀, x₁, …]` (exact length), `[x₀, …, *rest]`
  (at-least length, starred tail), `_` and bare `name` (catch-alls —
  `name` rebinds the subject), and `<pat> as name`. Item sub-patterns
  must be plain names or `_` — no literal, class, mapping, or nested
  sequence patterns, and no `if` guards. A `case` after a catch-all is
  an unreachable-case error.
- **Lowering**: the `match` is a right-nested `ite` over arm tests —
  first matching arm wins, exactly like Python. `case [x₀, …, *rest]`
  tests `len xs ≥ k` (`== k` without a star); `x_j` binds to
  `get_or xs (up j) <dead>` (total, like every generated list read —
  the default is unreachable under the arm test) and `rest` binds to
  `drop (up k) xs`.
- **Scoping**: pattern names are bound only inside their arm — a name
  bound on *every* arm (or on all arms plus the fallthrough path when
  the match isn't exhaustive) merges into the continuation env like an
  `if` merge; a name bound on some arms only reads as
  possibly-unbound after the match. Python actually leaks pattern
  bindings into the enclosing scope, but a non-taken arm would leave
  them unbound — the conservative merge matches Python's runtime
  behavior wherever it is well-defined.
- **Fallthrough**: without a catch-all arm a non-matching subject just
  skips the `match` (Python semantics) — the continuation runs under
  all tests false.
- Arms are ordinary statement sequences: `return`, `if`, `for`,
  nested `match`, calls all work. A `match` inside `for`/`while`
  bodies stays rejected with the other statement forms there.

The `drop`-bound tail is what makes **structural list recursion** go:
with `decreases=pa.len(v.xs)` (§Recursion), `f(t)` inside a cons arm
recurs on `drop (up k) xs`, and the generated `f_size` obligation
`of_nat (length (drop (up k) xs)) < of_nat (length xs)` discharges via
`length-drop` (the `lengths` ruleset) under the arm's `len ≥ k` path
condition. `insert`, `sum`, `map`, `filter`, insertion sort's
`insert(h, sort(t))` all take this shape:

```python
@pa.contract(ensures=True, decreases=pa.len(v.xs))
def insert(x: int, xs: list[int]) -> list[int]:
    match xs:
        case []:
            return [x]
        case [h, *t]:
            if x <= h:
                return [x, h] + t
            return [h] + insert(x, t)
        case _:
            return [x]
```

Nesting `match` on a *second* list gives **two-list traversal** — the
merge pattern: `match a: case [x, *as_]: match b: case [y, *bs]: …`
recurs on `as_`/`bs` (i.e. `drop` tails) under
`decreases=pa.len(v.a) + pa.len(v.b)`. `merge`'s length spec
`len result ≡ len a + len b` verifies; the three nested `cond`s its
step clause carries make the generated spec proof scale `grind`'s
`steps` budget past the 4M default. See `examples/merge_sort.py`.

### Slicing — `take`/`drop` splits

`xs[a:b]`, `xs[:b]`, `xs[a:]`, `xs[:]` work on `list[T]`/`str`/`bytes`
in bodies *and* in contract clauses (`v.xs[:b] == v.ys[:b]`). They are
the halving-split primitive: `xs[:k]` lowers to `take (up k) xs`,
`xs[a:]` to `drop (up a) xs`, `xs[a:b]` to
`take (up (b - a)) (drop (up a) xs)` — the same `take`/`drop` IR the
`match` machinery already emits, so `length-take`/`length-drop`/
`take-append-drop` (`lengths`/`elements` rulesets) give the spec
facts: `len (xs[:k] + xs[k:]) ≡ len xs` verifies, and a
`decreases=pa.len(v.xs)` recursion on `xs[:len(xs)//2]` discharges its
`…_size` goals under a `len xs ≥ 2` guard (`examples/merge_sort.py`).

Deltas and rejections:

- Bounds clamp at 0 via `up` (ℕ-sorted `take`/`drop` arguments): a
  possibly-negative *non-literal* bound is the §3.3 `up`-clamp delta
  and warns (`slice-clamp`) unless provably `≥ 0` — `len(xs) // 2`,
  a `requires`d `k >= 0`, or a `pa.range` binder all suppress it.
- Negative *literal* bounds are rejected at parse — Python's
  negative-index wrap (`xs[-1]` = last element) has no counterpart;
  write `xs[len(xs) - k:]`.
- Steps (`xs[a:b:s]`) are rejected.
- `xs[:]` is a no-op returning `xs` itself.

### `while cond:` — user invariants + a termination measure

A `while` loop verifies only when the contract annotates it — the loop
invariant and a termination measure are **yours**, not synthesized:

```python
@pa.contract(
    requires=v.n >= 0,
    ensures=v.result == 0,
    invariants={"loop": v.n >= 0},
    measure=v.n,
)
def countdown(n: int) -> int:
    while n > 0:
        n -= 1
    return n
```

- `invariants={"<label>": <prop>, …}` — one entry per `while`
  statement, matched in **source order** (labels are documentation and
  name the emitted helper `f_<label>`). The prop is a contract
  expression over the *pre-loop* variables — the same language as
  `requires`, so `pa.var.result` is out of scope. A tuple/list value
  is a conjunction of clauses (`{"l": (p, q)}` means `p ∧ q`).
- `measure=<int expr>` — an `int`-sorted contract expression in the
  same scope; the generated decrease decl requires
  `I ∧ cond ⇒ 1 ≤ m ∧ m[σ] < m` where `σ` is one body pass. With
  several `while`s use `measure={label: expr}` keyed by the same
  labels. `measure=` without `invariants=` is an error.

The encoding is native-`ℕ` fuel recursion like `f_rec`: a worker
`W : ℕ → caps… → accs… → accs…` with `W zero … = state` and
`W (suc k) … = cond test (W k … σ…) state`, a preservation decl
(`I ∧ C ⇒ I[σ]`), a decrease decl, and a clause-style `W_spec`
(`(k : ℕ) → state… → up m ≤ₙ k → I → (I × ¬C)[state ↦ W k state]`).
Post-loop each accumulator is `W (up m₀) …` — the invariant plus
`¬cond` at the result state are facts the function's spec proof can
use. A `while` under an `if` produces those facts *under* the branch
polarity, and the entry obligation `I` is discharged there too. Loop
state = every variable bound before the loop and assigned in the body
(sorted); read-only variables are captured constants (`caps`).

Restrictions — each rejected at compile time with a source location:
`break`/`continue`/`return`/`else` inside or on the `while`, a nested
`while`/`for`, `assert` or calls to contract functions inside, and a
body assigning no pre-bound variable. Names bound only inside the loop
are unbound after it (zero-iteration semantics). Nonlinear invariant
steps — `2s ≡ i(i+1)`-style — route through the solver channel
(§3.2): `<f>_<label>_pres`/`_dec` get `nlinarith` with the invariant
and loop condition as facts. Beyond both solvers, the manual channel
(`--holes` + hand-filled `?`, `@pa.lemma` facts) is the fallback.

### Calls: semantics worth knowing

- A callee `requires` is proved **unconditionally** at each call site —
  a call sitting under an `if` branch that never returns has its
  preconditions discharged up front anyway. Sound (stronger than needed),
  but a valid branch-conditional call may be rejected.
- The caller sees the callee's *contract*, not its body: `unfolding f`
  opens only `f`; applications of callees stay opaque to the tactics —
  all knowledge about `g(x)` comes from `g`'s proved spec.
- Calls in contract expressions stay forbidden — `ensures` cannot
  mention another function.

### Trusted wrappers — I/O via admitted specs

`@pa.contract` functions can call into the outside world (file I/O,
stdin/stdout, …) through **trusted wrappers**: an ordinary contract
function whose `requires`/`ensures` are propositions declared in a
hand-written `.antt` library (the `pa.antt` escape hatch above), and
whose *spec proof is a named hole* — `tactics=pa.tactics(
term="?trusted_<name>")`. `pyantt check --allow-holes` admits it by
signature; `--goals` prints exactly what is being assumed.

**The trust boundary is the spec, not the body.** The wrapper's body is
a stand-in the frontend can lower (it never runs); the real
implementation is a plain `def` — PyAnTT lowers only `@pa.contract`
bodies, so `open()`/`with`/`try` there are never even parsed — installed
by rebinding the wrapper's module attribute at the bottom of the file.
Nothing anywhere proves the wrapper satisfies its spec: a wrong spec
lets every caller verify anyway. That is deliberate — the same trust
model as Rattle's unconfined I/O contracts — and it means the *runtime*
side needs its own evidence (a pytest exercising the rebound
implementations), while strict `check` stays the gate for everything
pure: without `--allow-holes`, the hole is refused.

`examples/io_demo.py` + `examples/io_specs/` are the working skeleton.
The pieces that make it work:

- **The spec library is vocabulary, not code.** `io.specs` declares
  `unfoldable pub` propositions over an uninterpreted oracle
  (`file_at : List ℤ → List ℤ`, itself a `?` hole — "the bytes the OS
  would return"), plus pure helpers (`newline_count`) written in the
  *same shape the frontend emits* (`foldr` with the exact step λ the
  `for`-loop lowering generates) so a caller's `≡ foldr`
  characterization connects to them by computation.
- **Decl names must not collide** with generated `<fn>_spec` theorem
  names (`read_ok`, not `read_file_spec`) — the `use` import and the
  generated spec share one module scope. When a collision can't be
  renamed away in the library, `pa.antt(path, decl, as_="alias")`
  renames the import at the reference site instead.
- **Hypothesis shapes `grind` can read**: a callee's instantiated
  `ensures` arrives as one `let en : <the prop> = f_spec …` fact. A
  `⊎` of `×`s of `≡`s is case-split and rewritten by the tactic; a
  `×` of implication fields or a bare pair `≡` (`r ≡ (true, c)` needing
  `.0`/`.1` projection) it cannot use. Write the library propositions
  accordingly (`read_ok` in the example).
- **No `Option` payload in bodies**: the subset's `Option`-elim exists
  only as the `is None` Bool test — a wrapper that must hand content to
  a caller returns a `tuple[bool, T]` (`ok, x = f(…)`) instead of
  `T | None`.
- **`str` iterates as `str` at runtime but `ℤ` in the model** — content
  a body consumes should ride as `list[int]` (bytes/code points), which
  means the same thing on both sides.
- **Cross-module unfolding**: a helper the caller's proof must open
  (`io.specs.newline_count`) is marked `unfoldable pub` in the library
  and named through `unfolds=pa.unfolds("io.specs.newline_count")`.

### Recursion (`decreases=`)

A function may call **itself** when a decreasing measure is known:

- `decreases=<expr>` on `@pa.contract` — a single `int`-sorted
  expression over the parameters (the same contract-expression language
  as `requires`, minus `pa.var.result`). Example:
  `decreases=pa.var.b` for `gcd`, `decreases=pa.var.n - pa.var.m` for a
  compound measure, `decreases=pa.len(v.xs)` for structural list
  recursion through `match` (the tail binds to `drop`, whose
  `length-drop` fact discharges the size obligation).
- If `decreases=` is omitted, it defaults to the **first `int`
  parameter** — `fact`/`fib`/`sum_to` need no annotation. A function
  that calls itself with neither `decreases=` nor an `int` parameter is
  rejected.

The encoding is native-`ℕ` fuel recursion (the same pattern `for`
helpers use): a worker `f_rec` takes fuel `k` first — `f_rec zero` runs
the body with self-calls replaced by dead constants, `f_rec (suc k)`
rewires them to `f_rec k` — and the public `f` supplies `up <measure>`
as fuel. Each self-call site gets a `f_size` obligation "the
instantiated measure is strictly below the current measure", so a
non-decreasing call (`return f(n)`) is rejected by `antt check` on that
decl. The worker's spec is proved by clauses mirroring `f_rec`; each
call site's induction hypothesis carries an `up m' ≤ₙ k` premise, and
requires live *inside* the goal so IHs are usable as implications.

#### Mutual recursion

A call cycle of length ≥ 2 (`f → g → f`, or longer) is a
**mutual-recursion group**: the frontend detects it as a
strongly-connected component of the call graph, and the backend emits
the members' workers and worker specs inside AnTT `mutual` blocks.
Every group member needs a measure — `decreases=` or the first-`int`-param
default, independently per member — because AnTT termination-checks
`mutual` clauses: a mutual call may only pass the fuel variable bound
by the clause's own `suc` pattern, so each call consumes exactly one
unit of the *caller's* fuel. Each call site inside the group therefore
gets a size obligation "the **callee's** measure at the call arguments
is strictly below the **caller's** measure" — the same `f_size` shape,
generalized across the group. Functions outside the group call the
members through their ordinary public specs.

Caveats:

- **Scalar measures only.** `decreases=(n, m)` — a tuple/lexicographic
  measure — is rejected: no shared-fuel bound exists (chains keeping one
  component fixed can be unbounded, and AnTT rejects non-pattern fuel
  arguments). Write one `int` measure per member such that every
  cross-call strictly decreases it (e.g. a common `n + m` — see
  `examples/mutual_recursion.py`).
- Only same-module groups; a cross-module cycle reports an error (in
  practice the circular-import check fires first).
- `tactics=` is not supported on group members (generated IHs must stay
  in the tactic list — same reason as self-recursion).
- Calls back into the group inside a member's `for` loop body are
  rejected (the loop helper is emitted before the group's workers).
- Self-calls inside `for` loop bodies are rejected (the loop helper is
  emitted before the function exists).
- The measure only needs to *decrease* at each site — the arguments
  themselves are free (`gcd(b, a % b)` verifies; `a % b`'s bound comes
  from `native.Int`'s `mod-lt-abs`/`mod_nonneg` lemmas).
- Nested self-calls in arguments (`f(f(n-1))`, Ackermann-shaped) fail
  the size obligation — the manual-proof channel (`?` holes) is the
  fallback.

### Explicitly rejected (with a source location)

Unannotated `while` loops (they need `invariants=`/`measure=` — see
above), `break`/`continue`/`return`/`else`/nesting/`assert`/contract
calls inside a `while` body, `decreases=` tuples (lexicographic
measures — mutual recursion uses one scalar measure per member), mutual
recursion across modules, `tactics=` on mutually recursive functions,
calls to anything but a
contract function or `@pa.spec`/`@pa.lemma` name in the checked package
— builtins other than `len`/`abs`/`min`/`max`, uncontracted `def`s,
`obj.m()`, module objects, names imported from outside the checked
root, `from m import *`, circular imports —
keyword or `*args` call arguments, mutation of parameters,
attribute access other than `NamedTuple`/`@dataclass(frozen=True)`
fields, non-literal or negative or out-of-range tuple
subscripts, body-level list subscripts `xs[i]` (a proposition — use
`for x in xs`), 1-tuples, `tuple[int, ...]` (ellipsis), bare `Optional`/
`-> None`, bare `list` (no element type), unions other than `| None`,
strings, non-frozen `@dataclass`es and any
other class shape (no methods/inheritance — only `NamedTuple` fields,
`@dataclass(frozen=True)` records and `int` subclasses carrying
`__pa_bounds__` become types), `isinstance`,
`dataclasses.replace`/`fields`, field access on non-record values,
`try`/`with`/walrus, `raise` outside a `T | None` return or inside a
loop body, `match` on a non-`list` subject and `match` arms with
guards, non-name sub-patterns, or a case after a catch-all, module-level `assert` (only statement-level
`assert` inside contract bodies is meaningful), set/dict
comprehensions and comprehensions over `range(…)` or with multiple
`for` clauses (single-`for` list comprehensions work — §1), method
calls other than `xs.append(e)` (so `str.upper`/`split`/…,
`bytes.decode`/… are all out),
`*args`/`**kwargs`/keyword-
only parameters, other decorators, `global`/`nonlocal`, bitwise ops on
ints and in contract expressions (use `or`/`and`/`not` there), shifts, float `**`/`//`/`%`, `Fraction` `//`/`%` (rational
floor/mod have no surface), `Fraction`/`float` mixing, non-literal
`**` exponents on `Fraction`, `chr`/`ord`/`str(...)`/`bytes(...)`,
slice steps (`xs[a:b:s]`) and
negative-literal slice bounds, `math.*`, bare `x = None` (no
inferable `Option` type), and body-level `==`/`!=` between two
list values — no Bool decider exists for lists (element-wise
equality is a proposition), so value equality on lists stays a
contract-level `≡`; in bodies use `for x in xs` or `pa.len`.
Spec-decl rejections: a `@pa.spec`/`@pa.lemma` body that isn't a single
`return`, `pa.var.result` inside a spec body, recursive/cyclic spec
applications, cross-module spec applications, `proof=` on `@pa.spec`,
`name=` that isn't a valid identifier, and `tactics=` on recursive
functions.
Note that `bool` is *not* `int` here: `True + 1` is a sort error, where
Python would compute `2`.

## 2. Comparison with Rattle

Rattle is a Rust-like *systems* language: its contracts and proofs are
also written in AnTT, but it verifies a real compiler pipeline down to
native code. The contrast is instructive.

| | PyAnTT | Rattle |
|---|---|---|
| Surface language | Python subset | Rust-like: structs, enums, generics, traits, closures, iterators |
| First-class types | `int` (`ℤ`), `bool`, `float`, `Fraction` (`ℚ`), `str`/`bytes` (`List ℤ`), `tuple[…]` (`×`), `Optional` (`Option`), `list[T]` (`List`) | `u8`–`u64`, `usize`, `i32`, `f64`, `bool`, `String`, slices, `Vec`, `Option`, `Result`, user types |
| State | None — pure functions, immutable params | Mutable heap and references; specs see `x.now`, `x.old`, `x.new` |
| Control flow | `if`/`elif`/`else` + `for i in range(…)` + `for x in xs` (list spine) + `while` (user invariant + measure) + calls between contracted functions + self-/mutual recursion via `decreases=` | `for`, `while`, `loop`, `match`, recursion |
| Termination | `for` fuel is `up (b - a)`; `while`/recursion fuel is `up <measure>` + decrease obligations (`f_size` per call site, `<f>_<label>_dec` per `while`) | Loop invariants + `loop-i-measure`; recursive `f-size` metrics |
| Contracts | Multiple `requires`/`ensures` clauses | Multiple named `ensures` clauses, ghost specs, `specs/` libraries |
| Proofs | `first_of (omega, grind)`, else hand-edited `?` holes via `check --project` | Interactive: `bazel run *.dev` lists open goals; users write AnTT lemmas in `proofs/` |
| User lemmas | Hand-filled proof terms only; no rule-set extension | First-class: `pub` lemmas join the tactic's rule set |
| Output | Verdict only (`antt check` pass/fail) | Verified native code (x86_64-linux target) |
| Automation | `omega` + `grind` over `native.Int` | `auto`, `omega`, `grind`, `grw`, `simp`, `rw`, `search`, induction by hand |

Two consequences worth stating plainly:

- **PyAnTT is a strict subset of what Rattle can even express.** There
  is no way to state "the output is a permutation of the input" or "this
  loop preserves `i ≤ len`" — the IR has lists and single-binder `all`
  quantification but no heap and no existentials. Unbounded iteration
  verifies only with a user measure: `while` via
  `invariants=`/`measure=`, self-recursion via `decreases=`.
- **Rattle's answer to a hard goal is "prove it yourself".** Rattle
  generates open goals with the facts in scope and expects the user to
  discharge them with lemmas and tactics. PyAnTT emits one fixed tactic
  call per spec, and the manual channel (§3.4) is the equivalent
  fallback — coarser than Rattle's (no rule-set extension, no named
  open-goal reports inside Python source), but the same admit-or-prove
  model.

## 3. Why some provable-in-principle things cannot be proved

Verification failure has four distinct layers. Keeping them separate
matters: "the contract is false", "the contract is inexpressible", and
"the contract is true but the tactic can't find the proof" are different
situations with different fixes.

### 3.1 Inexpressible — the property cannot be stated

The contract language only sees parameters, `result`, `old`, `all`,
`any`, arithmetic, comparisons and the logical connectives. Consequently:

- Quantification is bounded and universal-only: `all(P for i in
  pa.range(...))` and the `for x in v.xs` element form cover
  "for all `i`, `result[i] == xs[i]`"-style statements (§1), but
  existentials (`any(...)` genexps), multi-generator nests, and
  filtered (`if`) comprehensions cannot be said.
- No calling *functions* in contracts: a contract cannot mention another
  contract function, so `ensures` of `f` cannot name `g` (bodies may
  call `g` — the caller reasons through `g`'s contract, never its
  body). The exception is `@pa.spec`/`@pa.lemma` propositions, which are
  transparent abbreviations — `requires=my_spec(pa.var.x)` works (§1).
- Quantified per-element facts of a loop's shadow `E` stay unprovable
  *by the default cascade*: `all(v.result[i] >= 0 ...)` can be
  *said*, and it verifies when the loop's `en` fact rewrites the helper
  away (the `out += [x]` clone), but `E`-summarized builders
  (`out += [x * x]`) need the induction over `E`'s clauses — which the
  generated `E_nonneg`/`E_length`/`E_fold` decls already carry (§2,
  "Shadow induction scaffolding"): the spec still has to *apply* them,
  via `tactics=`, a `@pa.lemma` premise plus a `?`-hole fill, or
  `pa.antt`. Records and enums do not exist either — nothing
  user-defined.
- No state: nothing like Rattle's `now`/`old`/`new`, so frame and
  mutation properties do not exist here.
- `pa.old` is a no-op (parameters are immutable), so it cannot express
  "the old value of a mutated variable" — there is nothing mutable.

### 3.2 Automation gaps — the property is statable but the tactic fails

Most spec proofs are discharged by
`first_of (omega (linear[, division]…), grind (linear[, division]…))`
— plus any `@pa.lemma` proofs of the module as always-on entries, or
a verbatim override via `tactics=` (§1). Understanding exactly what
those tactics read explains most failures.

**Nonlinear goals go to the bundled solver library.** A `×`-conjunct
of a spec (or an `assert`/`measure`/while-invariant goal) whose int
terms multiply or power two non-constant subterms is not given to the
cascade at all: it becomes a solver-lib call — `ring (reify atoms) tt`
for a bare `≡`, else `nlinarith (over ℤ_linear & <facts>) (reify
atoms) found tt`, where `<facts>` are the readable requires/path
binders (`×` binders appear as projections `h.0`, `h.1`, …).
`reify` abstracts everything else — calls, `cond`, collection reads —
as opaque atoms, so `mono x y ≥ 0` under `x,y ≥ 0` proves, and a
conjunct that still needs case splits stays on the cascade (extended
with `search positive`). Specs proved as a `let`-script (contract or
loop calls in the body) always keep the cascade on their int
conjuncts: `let`-bound `en` facts are out of `reify`'s reach for the
ℤ channel.

**Rational goals go to the `reals` solver.** A `×`-conjunct whose
leaves are all `Fraction` comparisons (`==`, `!=`, `<`, `<=`, `>`,
`>=`, including negated shapes) is proved by a `with ℚ_algebra […]`
term: the goal's ℚ subterms are `reify`'d into atoms, then `rw`/`simp`
fold literals and bridge `of_int`/`fraction` spellings before `lin`,
`refute`, `decide`, or `to_≡` closes the leaf. Unlike `first_of`, a
`with` term *can* ▸-feed hypotheses — requires binders, `rq`/`en`
let-facts from instantiated callee contracts and loop helpers, and
`specref` abbrev bodies all reach the solver (readable `≤`/`<`/`≡`
hypotheses feed through `of_<`/`of_≡`). `reify` normalizes the
arithmetic — `s.b − a − f ≡ s.b − (a+f)`-shape ensures verify without
matching the stated term's association. What it does not cover:
nonlinear products of two non-constant terms (`x*y` is an opaque
atom), `⊎`/`→`-shaped props, and non-`Fraction` leaves in the same
conjunct — those keep the cascade or `tactics=`. The `reals` lib is
mounted automatically into emitted projects when any spec uses it.

**`omega` reads linear arithmetic.** With the `linear` ruleset it sees
through the `ℤ` encoding (`up`, `down`, `of_nat`, `𝟘`, `𝟙`) and proves
goals in the Presburger fragment: sums, differences, comparisons,
equations. With `division` it additionally knows the Euclidean facts
`a = b·(a/b) + a%b` and `0 ≤ a%b < |b|`. Anything `omega` cannot parse
as linear arithmetic — `cond`, `^`, `Bool` coercions, `≡` on non-arithmetic
terms — it refuses immediately.

**`grind` adds search.** It splits on `Bool` hypotheses and `cond`
branches (this is what verifies `if`-returning bodies like `max_of`),
does congruence-style reasoning and bounded lemma search over the
imported rulesets. Its budget is finite (a step limit per call).

Concrete failures this produces:

- **Nonlinear arithmetic past `nlinarith`.** The solver channel
  covers polynomial identities and sign reasoning over products, but
  not facts that need a chosen product hint — `x² − 2xy + y² ≥ 0`
  needs `square (x−y)` — or any real reasoning about `/`, `//`, `%`
  (reify makes them atoms), `getelem`, or callee/`loopcall` results.
  The manual channel remains the fallback.
- **Disjunctions from order.** `x ≤ y → (x < y) ⊎ (x ≡ y)` (trichotomy
  for `ℤ`) is rejected: it is true, but closing it needs a
  case split on the underlying `ℕ` comparison that the `linear` ruleset
  does not expose to `grind`. In Rattle the user would prove this once
  as a lemma and add it to the rule set; PyAnTT's answer is the manual
  channel (§3.4) — admit the spec by signature or prove it by hand.
- **`Bool` equalities.** `(b₁ ≡ b₂)` goals reduce to `beq`/`eqb` lemmas;
  `grind` finds the simple ones (e.g. `is_positive x ≡ true` from
  `x > 0`) but not compositions.
- **Deep `cond` nesting.** Each `if`/`match` doubles the cases `grind`
  must split; beyond a handful of branches the step budget runs out.
  The generated proofs scale `grind`'s `steps` call-arg with the goal's
  `ite` count past the 4M default (up to antt's 12.8M cap), which is
  what carries the 3-`cond` clauses of a nested-`match` `merge` — truly
  deep nests still hit the cap.
- **Wide `or` clauses with negated disjuncts.** Stating "rejected ⇒
  one of these failure modes" as a single clause — `v.result == True
  or f₁ or f₂ or (req₃ and not P₃) or (req₄ and not P₄) or …` — lowers
  to a `⊎` spine that `grind` must navigate by committing `inl`/`inr`
  and then *proving* the chosen disjunct. A disjunct headed by (or
  `and`-carrying) `not` forces the expensive half of that search:
  `grind` splits the context's `Bool`s trying to refute the prop, and
  cannot tell "needs one more split" from "unprovable", so a clause it
  cannot close burns the whole budget — `grind stopped at its own
  limit of depth for a case split`, past the 12.8M-step cap, even for
  two `req and not P` disjuncts. Two workarounds, both used by the PoC
  suite: restate each negated condition *positively* (`x <= 0` instead
  of `not (1 <= x)` — for an `unfoldable` spec-prop library this means
  shipping a `no_*`/`is_empty` prop alongside `has_*`); or split the
  clause into one shallow `premise or (v.result == False)` clause per
  failure mode — the contrapositive reading, which gives every clause
  a cheap side for `grind` to close. The `deep-disjunction` warning
  flags the failing shapes (two or more `and`-nested-`not` disjuncts,
  or five or more bare `not` disjuncts, in one `or` clause); flat
  `or`-chains of plain comparisons stay quiet — those are the shapes
  `grind` navigates cheaply.

### 3.3 Semantic mismatches — proved, but not quite Python

`pyantt check` (and `emit`) prints a
`warning: <file>:<line>: <message>` to stderr for each construct whose
verified semantics diverge from Python's *and whose divergent corner is
exercised* — a `//` with a possibly non-positive divisor, a total `x/0`,
a `raise` lowered to `none`, a `bytes`/`str`/bounded-int annotation, a
possibly-negative contract index or slice bound. Warnings never fail
the check (the
exit code is unchanged); `--warnings-as-errors` turns them into exit 1.
The suppression rule is uniform: a warning disappears when the dangerous
operand is *provably* safe — a literal, a `bint` lower bound ≥ 1, or a
`requires` sign fact like `pa.var.d > 0` / `pa.var.d != 0` (exactly the
guards this section recommends). Rejected constructs (`Fraction`/`float`
mixing, `xs[i]` in bodies, …) need no warning — they already fail at
parse with a named reason — and `assert` fails *verification* rather
than warning: a proved `assert` is a theorem, strictly stronger than
Python's runtime check. `==` on floats is IEEE `eq` in bodies and
contracts alike — faithfully `nan != nan`, like Python — so it does not
warn either.

- `//` and `%` compile to AnTT's **Euclidean** division
  (`a = b·(a/b) + a%b` with `0 ≤ a%b < |b|`). For a *positive* divisor
  this coincides with Python's floor semantics; for a **negative**
  divisor both quotient and remainder differ (`-7 // -3` is `3` and
  `-7 % -3` is `2` in AnTT's `ℤ`, versus `2` and `-1` in Python), and
  `x // 0` yields `0` instead of raising `ZeroDivisionError`. A contract
  proved here is a theorem about AnTT's operators, so it can be *false
  in Python* for negative divisors — put `pa.y > 0` in `requires` when
  it matters.
- `int` is unbounded `ℤ` — actually *more* faithful to Python than
  Rattle's fixed-width `u32`/`i32` (whose specs must reason about
  overflow), but it also means no wrap-around lemmas exist.
- Floats are *exact* IEEE-754 binary64 (via the vendored `RattleIeee`
  model), but `omega` knows nothing about `Float`: goals about computed
  float results mostly need `grind`'s case-splitting or the manual
  channel. Literal/closed computations do verify.
- `-> T | None` **implicitly wraps** bare `T` returns in `some` —
  `return 5` verifies `result ≡ some 5`, where Python would return the
  plain `int` `5` (a type error under a strict reading of the
  annotation). The subset deliberately picks the `Option`-return
  convention; write `return Some(5)` for the explicit form or
  `return None` for `none`.
- An empty tuple subscript like `t[i]` with a non-literal index is
  rejected rather than treated as out-of-bounds — Python would raise
  `IndexError`/evaluate `i`; here it must be a literal in range.
- Contract `xs[i]` never raises: it is `get_elem?`, so out-of-range
  gives `none` and a negative *non-literal* index silently clamps to
  `xs[0]` via `up` (literal negatives are rejected at parse). Python's
  `xs[-1]` = last element does **not** translate — there is no
  negative-indexing surface.
- Slices `xs[a:b]`/`xs[:b]`/`xs[a:]` clamp their bounds at 0 via `up`
  the same way: a bound that can go negative gets `xs[k:] ≡ drop 0 xs
  ≡ xs` (resp. `xs[:k] ≡ []`) where Python wraps around from the end
  (`xs[-2:]` is the last two elements). Guarded bounds —
  `requires=…k >= 0`, `len(xs) // 2`, `pa.range` binders — are
  faithful; negative *literal* bounds are rejected at parse, so the
  clamp only silently differs on provably-unreachable paths or
  genuinely negative inputs the contract didn't rule out.
- `Fraction`'s `/` is `native.Rat`'s **total** division: `x / 0`
  computes a junk `𝟘` (`inv-zero : inv 𝟘 ≡ 𝟘`) where Python raises
  `ZeroDivisionError` — put `pa.var.d != 0` in `requires` when it
  matters. The same convention covers `x ** -k` (`1 / x**k`) and a
  computed `Fraction(n, d)` (lowers to `of_int n / of_int d`; a
  *literal* `d = 0` is rejected at parse).
- `Fraction` values **auto-reduce**: `native.Rat` stores lowest
  terms, so `Fraction(2, 4).denominator` reads `2` (not `4`) and
  `≡` is value equality — `Fraction(1,2) == Fraction(2,4)` verifies.
  That is exactly Python's semantics (`Fraction.__eq__` compares
  values, `.numerator`/`.denominator` return reduced parts), but note
  *why*: the model is the quotient `Frac/Same`, not a pair of ints.
- `Fraction` never mixes with `float` — `x + 1.5`, `x == 0.5` are
  rejected. Python would coerce to a `float` approximation; there is
  no faithful `Float → ℚ` promotion and an approximate result is
  worse than a rejected program.
- `x ** 2 ≡ x * x`-style Fraction goals are **beyond the cascade**:
  `rpow`'s clauses sit behind `native.Rat`'s `computes` unfolding,
  which neither `omega`/`grind` entries nor `tactics=` can reach.
  The op itself emits fine (`x ** 2` in a body verifies any spec the
  goal doesn't re-derive); equalities about it go to `?` holes /
  `pa.antt`. Likewise closed-literal equalities like
  `Fraction(1,2) + Fraction(1,3) == Fraction(5,6)` — `≡` on ℚ compares
  `den-pos` proof fields, so even `refl` fails; `sound`-based proofs
  live in the manual channel.
- `str` and `bytes` are `List ℤ` with **no element bounds modeled**:
  a `bytes` parameter's elements are arbitrary ints unless the
  contract `requires` them `0 ≤ b ≤ 255` (via `all(0 <= b and b <= 255
  for b in v.data)` or the `pa.range` index form); `str` elements are
  arbitrary ints likewise (Python's code-point range isn't enforced).
  `"é"` lowers to `[233]` — multi-byte encodings, normalization and
  locale concerns are all out of scope.
- Bounded-int wrappers (`class U8(int): __pa_bounds__ = (0, 256)`)
  have **no wrap-around and no runtime checks**: a `U8` value is just
  `ℤ`, and `x + y` never wraps — instead, producing a `U8` that might
  exceed `255` *fails to verify* unless the contract proves
  `x + y < 256` (no overflow = compile-time rejection, the opposite of
  C-style wraparound). The bound is a contract-level certificate
  attached at annotation boundaries — params, returns, annotations —
  not tracked through intermediate expressions: `x: U8` followed by
  `x = x + 1` re-checks at the next `-> U8`/call boundary, where the
  generated `ensures`/`requires` must hold. `U8(e)` is also no-op:
  unlike a real `int` subclass constructor it does not call
  `int.__new__`, it just re-labels the term — matching how Python's
  own `U8(x)` would produce a `U8` whose bound the caller asserts.
  `Optional[U8]`/`list[U8]` bounds are per-payload/per-element
  (`(x ≡ none) ⊎ …` / `∀ i ∈ [0, len)`); goals needing to instantiate
  the quantified element fact are automation-gap territory (§3.2), same
  as user-written `all(…)` requires. `dict`/`set` wrappers remain out
  of scope — there is no cheap assoc-list encoding.

### 3.4 The escape hatch: manual proofs

Rattle's workflow is built around open goals: the checker prints the
goal, the facts in scope (`known.loop-i.invariant`, `known.push.ensures`),
and the user writes lemmas until `bazel build` is green. PyAnTT exposes
the same channel for goals beyond `omega`/`grind` — and two
lighter-weight escapes come first: a `@pa.lemma` registers a
user fact into every generated proof's tactic list (its own proof is
generated by the cascade, or points at a `proof="file.antt#decl"` decl),
and `tactics=` hands a single spec's `first_of` list over verbatim. When
even that is not enough, the spec files remain hand-editable:

```sh
uv run pyantt emit prog.py -o build/        # or: check prog.py --holes -o build/
$EDITOR build/src/prog.antt                 # replace `first_of (...)` with
                                            # `?<fn>_spec` or a proof term
uv run pyantt check --project build --allow-holes --goals
```

- `check --project DIR` re-checks an emitted project **in place** —
  needed because `emit`/`check` wipe `src/*.antt` before regenerating,
  which would erase the edits.
- A `?name` hole makes the declaration *admitted by signature*: with
  `--allow-holes` the check passes and dependents still typecheck;
  `--goals` prints each hole's context and `⊢ goal`. Strict `antt check`
  (no flags) still rejects holes — it remains the gate.
- Holes can be filled with any AnTT proof term (`omega (linear)`,
  `grind (linear)`, a `let`-scripted proof, a lemma application) — the
  generated imports keep the rulesets in scope.
- `check --holes` / `emit --holes` emits every `*_spec` as `?spec` up
  front (all-manual mode).

The honest caveat: `--allow-holes` admits **any** unfinished hole by
signature, so a green `--allow-holes` run means "checkable, with these
open goals" — not "verified". Trust strict `check` (or a hole-free
`--allow-holes` run, which `--goals` can confirm).

## 4. Practical guidance

- Prefer contracts in the linear fragment: bounds (`>=`, `<=`),
  differences, and `==` on results of straight-line arithmetic.
- `if`-returning bodies verify when the postcondition is a `×`/`⊎`
  combination `grind` can split — `max_of` is the canonical example.
- Bool-returning functions verify well when `ensures=pa.result` and the
  body is a comparison the `linear` ruleset can reflect (`x > 0` →
  `ltb 𝟘 x ≡ true`).
- If a contract fails, first check whether it is *false* (AnTT prints
  counterexample-style values for arithmetic goals). If it is true but
  rejected, it is in §3.2 — either restate the goal in a more linear
  form, or take it through the manual channel (§3.4): `emit`, replace
  the spec's `first_of (...)` with `?<spec>` or a hand proof, and
  `check --project`.
