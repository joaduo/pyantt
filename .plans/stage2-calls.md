# Stage 2 — Calls between contracted functions

Status: **done** — implemented, tested (89 green incl. e2e), docs updated.
Note: `.plans/roadmap.md` is absent from this checkout (archived with the
earlier plans), so its "mark implemented" step had no file to update;
the stage-2 entry should link here.

Plan for agent execution. Read `AGENTS.md`, `.plans/roadmap.md` §Stage 2,
`docs/rattle-comparison.md` §2 and `docs/subset.md` §1/§3 first.
**Depends on Stage 1** (manual proofs): callee `requires` that automation
can't discharge need the hole channel.

## Goal

`f` may call another `@pyantt.contract` function **in the same module**;
the caller's spec is proved using the callee's *proved* spec
(`requires` become subgoals, `ensures` become hypotheses). Recursion and
cross-module calls stay rejected.

## Verified facts (already confirmed — do not re-research)

- AnTT proof terms support `let`: `let x : T = e in rest` — the rattle
  skill documents `let step : a ≡ b = grind_qf only (fact) in grind only
  (step, ..)` for exactly this hypothesis-threading pattern.
- Tactics are terms that take lemma/hypothesis lists:
  `omega (h1, h2)`, `grind (lemma, h x)`, `first_of (assumption, omega)`,
  `simp (a, b)`, `only (…)` *excludes* in-scope hypotheses.
- `×` is a flat n-ary product: `(a, b, c) : A × B × C`, projections
  `.0` `.1` `.2`.
- `unfolding f` opens only `f`: in `quad_spec`, `unfolding quad` exposes
  quad's body, and `twice (twice x)` inside it stays an **opaque
  application** — the caller sees the contract, not the body. Exactly the
  semantics we want.
- Names are visible only *below* their declaration → callees must be
  emitted before callers → backend must topologically sort.
- Spec shape: `g_spec : (p₁ : T₁) → … → (req₁) → … → (ens₁) × (ens₂) × …`
  — one proposition binder per `requires` clause, ensures conjoined by `×`.
  Applying `g_spec a₁ … aₙ rq₁ … rqₘ` yields a proof of the conjoined
  ensures instantiated at the args.
- `pr.var.result` renders as `f args` (the function applied to its
  params) — spec goals already talk about applications.
- `Expr.result` / `Expr.var` carry **Python parameter names** in
  `value`; contract `Expr`s can be substituted by walking `children`.

## Spikes (do FIRST — hand-write `.antt`, get `antt check` green)

Build a scratch project under `/tmp` (mounts: `"std"` →
`~/.local/share/pyantt/lib`, `"native"` → `…/lib/native`,
`"native-extensions": ["nat"]`) replicating what the backend will emit for
`quad(x) = twice(twice(x))`. Answer, in order:

1. **Let-bound hypotheses**: does
   `let h : P = proof in first_of (omega (linear), grind (linear), h)`
   (or `grind (h)`, or bare `assumption`) actually *use* `h`? Do let-bound
   facts count as "hypotheses in scope" for tactics, or must they be
   passed explicitly in tactic lists? Try both.
2. **`×`-goal spec application**: `twice_spec` returns a proof of
   `ens₁ × ens₂`. Can the caller project it (`p.0`, `p.1`) and feed
   projections to tactics? Or does `grind` split `×` hypotheses
   automatically? Test with a 2-ensures callee.
3. **Proof terms as tactic args**: is `first_of (omega (linear), grind
   (linear), some_let_name)` accepted — bare proof terms inside
   `first_of`/tactic lists?
4. **Definition order**: confirm use-before-def is rejected and that
   emitting callee-then-caller fixes it.
5. **Nested calls**: `twice (twice x)` — verify inner-first let ordering
   works (inner `requires`/`ensures` established before outer's).
6. Record exact working syntax at the bottom of this file
   ("Spike results") — the backend emits precisely this shape.

If spike 1 or 3 fails, fallback: pass every accumulated proof term
explicitly in each tactic's list (`grind (en.0, en.1, rq)` style) — the
rattle skill confirms tactics accept `(lemma, h x)` entries.

## Design

### Frontend (`frontend.py`, `body.py`)

- `parse_file` becomes two-pass:
  1. **Signature pass**: for every `@contract` FunctionDef, parse name +
     param types + return type only (reuse `_annotation_ty`; skip
     contracts/body). Build `sigs: dict[str, Signature]` where
     `Signature = (params: dict[str, Ty], return_ty: Ty)` — a small
     dataclass or namedtuple; do NOT build `Function` yet.
  2. **Extraction pass**: as today, but `BodyCompiler` gets
     `symbols=sigs` and `self_name=node.name`.
- `BodyCompiler._value_in`, `ast.Call` branch → `_call(node, env)`:
  - `func` must be `ast.Name` present in `symbols`. `ast.Attribute`
    (`obj.m()`), other `ast.Name` (unknown or uncontracted), builtins
    (`len`, `abs`, …) → `PyanttError` naming the function and noting only
    same-module `@pyantt.contract` functions are callable.
  - `self_name` in `symbols` → recursion: `PyanttError("recursion is not
    supported yet (roadmap Stage 5: @pr.decreases)")` — Stage 5 will
    relax this.
  - No keyword args, no `*args` (already rejected function-wide).
  - Arity check against `symbols[name]`; compile each arg via `_value`.
  - Emit `Expr("call", sort=<callee return_ty>.sort, value=<python name>,
    children=args, loc=loc)`. Sort drives all existing checks
    (`return` type match, `_bool_test` coercion, comparisons) for free.
- After all functions extracted: build call graph from `call` nodes in
  each `fn.body` (walk `children`). Self-loops already rejected; detect
  cycles of length ≥ 2 → `PyanttError("mutual recursion is not supported")`
  naming the cycle. Store nothing extra on `Function` — recompute where
  needed or add a `calls: tuple[str, ...]` field (frozen dataclass, cheap;
  your choice, keep it consistent).
- Contract expressions: unchanged — `contracts.py` already rejects
  non-`pr.*` calls; keep it that way (roadmap: calls in clauses stay
  forbidden).

### IR (`ir.py`)

- Document new kind: `call  value: callee python name, children: arg
  Exprs, sort: callee return sort`.

### Backend (`backend.py`)

- `render_project`: per module, build `py_name → Function` and
  `py_name → antt_name` maps; **topologically sort** functions so every
  callee precedes its callers (Kahn's algorithm; cycles pre-rejected).
  Pass the maps into `_RenderCtx` (`ctx.module_fns`, `ctx.antt_names`).
- `_Renderer.render`, `kind == "call"`: `f"{antt_name} {' '.join(args)}"`
  — args render self-delimited (binops/ites/calls all parenthesize or
  atomic). No import needed (same module).
- **Spec proof generation** — replace `_proof` for functions containing
  calls:
  1. Collect call sites by post-order walk of `fn.body` (children before
     parents → inner calls first; `twice(twice(x))` yields inner then
     outer). Each `call` node occurrence is a site.
  2. Substitution helper `subst_contract(expr, param_map, result_expr)`:
     walk the callee's `requires`/`ensures` PROP `Expr`s; replace
     `var(name)` where `name` is a callee param with the corresponding
     arg `Expr`; replace `result` nodes with the **call node itself**
     (it denotes `g args`). `old` nodes: substitute inside (backend
     renders `old` as its child anyway — params are immutable).
  3. For each site, in order, emit let-bindings (names `rq{n}`, `en{n}`
     freshened against params/hypotheses):
     - For each instantiated callee `requires` clause `R'`: 
       `let rqK : R' = first_of (<tactics>, <prior hyps>) in`
       — tactic sets computed like `_proof` (`linear` always, `division`
       when `//`/`%` appear in the instantiated clause; scan the
       *instantiated* exprs, not just fn's own).
     - Then `let enK : <ensures×goal instantiated> = g_spec A… rq… in`.
       If the callee has multiple ensures clauses, the type is the `×`
       chain; extract per-clause hypotheses via projections per spike 2.
  4. Final proof: `first_of (omega sets, grind sets, <all ensures facts
     as tactic args>)` — the caller's own ensures goal is proved from
     callee facts + caller requires (already in scope as `h`, `h1`, …).
  5. Nest the lets: `f_spec args hyps = let rq1 : T1 = p1 in let en1 :
     T2 = g_spec … in … first_of (…)`.
- `unfolding` line: unchanged (`unfolding f` only — callees stay shut).
- `_uses_divmod` scan must include instantiated callee contract trees of
  every called function (add them to `trees` in `_proof`).
- Ensure hygiene: generated let names can't collide with param names or
  `h`, `h1`, … — reuse `_hyp_name`-style freshening.

### Semantics note (document, don't fix)

- A call under `ite` (e.g. inside an `if` branch that doesn't return) has
  its `requires` proved **unconditionally** — sound (stronger than
  needed) but may reject valid branch-conditional calls. Requires of a
  call that only happens on one path are still discharged up front.
- Identical call terms duplicated by env-merging (`ite`) produce
  duplicate obligations — correct, possibly wasteful. Structural dedup is
  an optional optimization; skip unless trivial.

## Implementation steps

1. Spikes → record results in this file.
2. `ir.py`: document `call` kind.
3. `frontend.py`: signature pass + `BodyCompiler` symbols/self_name.
4. `body.py`: `_call` + `ast.Call` branch (keep the rejection for
   non-name/attribute/unknown).
5. `backend.py`: topo sort, `call` rendering, substitution, let-script
   proof generation.
6. Tests (below), docs (below).

## Tests

Unit (`tests/test_frontend.py`):

- `quad`/`twice` same-file: `call` node, sort INT, callee name in `value`.
- Unknown callee → `PyanttError` "only @pyantt.contract" / "unknown".
- Call to uncontracted module-level `def` → rejected.
- Self-call → rejected with "Stage 5"/`decreases` in message.
- Mutual recursion `f↔g` → rejected "mutual recursion".
- Arity mismatch, keyword args, `obj.m()`, `len(x)` → rejected.
- Call in contract expression still rejected; call in `if` condition and
  in ternary/`IfExp` works; `return g(x)` type-matches via sort.
- Render smoke: emitted `.antt` has `twice (twice x)`-style application,
  `let` bindings, `twice_spec` application, callee textually before
  caller.

E2E (`tests/test_e2e.py`):

- `quad(x) = twice(twice(x))` with `ensures=result == 4*x` verifies —
  the roadmap exit criterion.
- A caller that can't discharge callee `requires` fails loudly (e.g.
  callee needs `y > 0`, caller has no such hypothesis) → antt exit 1.
- Two ensures clauses on callee → both usable as hypotheses (choose an
  ensures pair the tactic can chain, e.g. `result == 2*x` and
  `result >= 0`).
- Call whose result feeds another call's argument and a comparison.

## Docs to update

- `docs/subset.md`: calls now supported (same-module `@contract` fns);
  update rejected list (calls between verified functions no longer
  rejected; recursion/mutual/cross-module/contract-position calls still
  are); note unconditional-requires semantics.
- `docs/rattle-comparison.md` §2: verdict ❌ → ✅.
- `AGENTS.md`: conventions — `call` IR node, topo sort in backend,
  let-script proofs.
- `.plans/roadmap.md` Stage 2: mark implemented, link this file.

## Exit criteria

- `quad(x) = twice(twice(x))` verifies end-to-end (roadmap criterion).
- Caller that can't discharge a callee `requires` fails loudly.
- Recursion/mutual/cross-module/contract-position calls rejected with
  clear messages (recursion's points at Stage 5).
- `uv run pytest tests/ -q` green.

## Spike results (verified against bundled antt)

Working emission shape — all of the following verified green:

```antt
quad_spec : (x : ℤ) → ((quad x ≡ (of_nat 4 * x)))
unfolding quad
quad_spec x =
  let en1 : (twice x ≡ (of_nat 2 * x)) = twice_spec x in
  let en2 : (twice (twice x) ≡ (of_nat 2 * (twice x))) = twice_spec (twice x) in
  first_of (omega (linear), grind (linear))
```

1. **Let-bound hypotheses are automatically in scope** for `omega`/`grind`
   — no need to name them in tactic lists. Control test (no lets) fails, so
   the facts genuinely do the work; `grind` does NOT unfold the callee on
   its own (`twice (twice x)` stays opaque — antt even suggests
   `unfolding quad twice` on failure, but refuses to keep it).
2. **`×`-goal spec application**: `g_spec a rq` yields a proof of
   `ens₁ × ens₂`; the conjunction is usable by downstream tactics
   *automatically* (a later `let rq : (𝟘 ≤ g x)` discharged via the second
   conjunct). No `.0`/`.1` projections needed.
3. **Bare proof terms are REJECTED inside `first_of`** — "first_of takes a
   list of calls of tactics". Hyps may go inside a tactic's list
   (`omega (linear, en1, en2)` works) but are unnecessary per (1).
4. **Use-before-def rejected**: "a declaration sees only what stands above
   it" → topo sort confirmed necessary.
5. **Nested calls**: post-order let emission (inner site before outer)
   works; `rq` lets and `en` lets interleave fine.
6. **Call args need parens when non-atomic**: `twice of_nat 2` parses as
   `(twice of_nat) 2` → type error. Emit `f (of_nat 2)`, `f (g x)`;
   atomic renders (`x`, `𝟘`, `𝟙`, numerals) stay bare.
7. **Undischarged requires fail loudly**: the `let rq : R = first_of(…)`
   is rejected ("the goal does not follow from what it read"), exit 1.

## Risks / open questions

- Proof-term size: each call site adds lets; deeply nested calls grow
  linearly — watch `--step-limit`/check time (macOS ~0.5 s base + per-decl).
- `×`-projection syntax unverified → spike 2 decides; worst case emit
  per-clause accessor specs or restructure the ensures goal.
- `assumption`/let-visibility semantics unverified → spike 1 decides;
  fallback is explicit tactic lists.
- Forward references in Python source are fine (signature pass sees all
  defs) — topo sort handles emission order.
