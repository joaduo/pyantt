<!-- project: pyantt -->

# Named constants for IR kinds and protocol tags

# Named constants for IR kinds and protocol tags

**Status: completed** — four commits, one per vocabulary:

- `cae4bea` ir: `ExprKind` + `SLICE_MARK` (Expr.kind tags + the
  `Expr.value` slice-marker protocol tag)
- `21c38fc` ir: `TyKind` (Ty.kind tags, ctors, sort-property keys)
- `4308c60` imports: `ImportKind` (Import.kind tags + consumers)
- `3165c0b` ir+imports: `SpecKind` (SpecDecl.kind, incl. backend.py's
  `d.kind` sites) and `SymbolKind` (resolve_symbol result tags — placed
  in imports.py, not frontend.py, because body.py/contracts.py consume
  them and can't import frontend without a cycle)

Verification: `uv run pytest tests/ -q` = 678 passed after the final
commit; grep over `src/pyantt/` shows remaining kind literals only in
backend.py (out of scope) and one `frontend.py` "requires"/"ensures"
clause-tag local (not a covered vocabulary). Values byte-identical —
move-only.

## Context

Stringly-typed vocabularies are compared ~300 times across `src/pyantt/`:
`Expr.kind` (~38 tags: `const`, `var`, `binop`, `cmp`, `ite`, `call`,
`specref`, `anttref`, `loopcall`, `shadowcall`, `foldcall`, `getelem`,
`getor`, `take`, `drop`, `lfold`, `oget`, `isnone`, `proj`, `attr`,
`record`, `tonat`, `ofnat`, `result`, `old`, `neg`, `ofint`, `frac`,
`rnum`, `rden`, `not`, `append`, `len`, `tuple`, `list`, `some`,
`none`, `all`, `any`, `pand`, `por`, `pnot`, `coerce`, `forall`,
`nconst`, `pconst`, `hole`), `Ty.kind` (~13: `int`, `bool`, `float`,
`prop`, `nat`, `tuple`, `option`, `list`, `record`, `rat`, `str`,
`bytes`, `bint`), import-binding kinds (`module`/`symbol`/`outside`
in `imports.py`), `_Package.resolve_symbol` result kinds
(`fn`/`spec`/`record`/`badrecord`/`module`/`noncontract`/`outside`/
`unknown` in `frontend.py`, consumed by `body.py`/`contracts.py`),
`SpecDecl.kind` (`spec`/`lemma`), and loop-helper tags (`fold` acc
ops, helper kinds). `Sort` is already an `Enum` and `ir.py` already
has module constants (`LOOP_ACC`, `LFOLD_ELEM`, …) — this plan
extends that precedent.

## Scope

1. In `ir.py`, define the vocabularies next to their types:
   - Expr kind constants — a small namespace (e.g. `class K:` or
     module-level `EXPR_CONST = "const"` …; pick whichever reads
     better, but ONE place). Values must stay byte-identical strings.
   - Ty kind constants likewise (`TY_INT`, … or a `TyKind` namespace).
   - Do NOT convert to `Enum` — `Expr.kind`/`Ty.kind` are plain `str`
     fields compared with `==`/`in` across modules; `StrEnum` would
     work but constants are the smaller diff. If a `StrEnum` is
     clearly cleaner, justify it in the commit message.
2. `imports.py`: constants for `Import.kind` values.
3. `frontend.py`: constants for `resolve_symbol` result kinds and
   `SpecDecl.kind` (`spec`/`lemma`) — each vocabulary next to its
   producer; consumers import the constants.
4. `body.py`/`contracts.py`/`warnings.py`: replace literal comparisons
   and constructions with the constants. Mechanical, no behavior change.
5. backend.py is OUT of scope for kind constants beyond what falls
   out naturally — its AnTT-syntax constants land in the follow-up
   refactor (backend becomes a package with its own constants module).

## Rules

- Move-only refactor: every constant keeps its exact string value;
  `uv run pytest tests/ -q` must stay green at every commit.
- One commit per vocabulary (ir kinds, ty kinds, import kinds,
  resolve_symbol/spec kinds) so review is easy.
- Do not rename public names; `pyantt.__init__` surface unchanged.
- Update `docs/`/`AGENTS.md` only if they mention the literal tags.

## Acceptance

- No `kind == "<literal>"` / `Expr("<literal>"` / `Ty.kind ==`
  literals remain for the covered vocabularies (grep-verifiable).
- Full test suite green; generated `.antt` output unchanged.
- Constants live next to the type they describe, not in a global
  grab-bag module.
