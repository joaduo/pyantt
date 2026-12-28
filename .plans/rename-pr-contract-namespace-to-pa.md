<!-- project: pyantt -->

**Status: completed**

# Migrate the contract surface fully to `pa` / `pa.var`

## Context

The project was renamed PyRattle → PyAnTT (commit `00ec69a`), but all
examples, tests, docs and plan docs still write `import pyantt as pr`
and `pr.var.x` — leftovers of the old name ("PyRattle" → `pr`). The
target convention is `import pyantt as pa` with `pa.var.x`,
`pa.contract`, `pa.old`, `pa.all`, `pa.any`, etc.

Verified facts about the current implementation:

- `pr` is **not an enforced namespace**. The frontend collects
  whatever alias the `pyantt` module is imported under
  (`_pyantt_names` in `frontend.py`) and resolves attributes relative
  to it. `import pyantt as pa` + `pa.var.x` already parses today.
- Variables are only reachable via `<module>.var.<name>` (or a
  module-level `v = <module>.var` alias). Bare `pr.x` is rejected —
  there is **no backwards-compat shorthand**, and none should be
  added. The migration keeps that strictness: `pa.var.x` is the only
  form.
- `src/pyantt/__init__.py` exports a real `pr = _PrModule()` object
  (in `__all__`) alongside top-level `var`/`requires`/`ensures`
  `_Symbol`s named `"pr.var"` etc. Rename the export to `pa`.
- Known cosmetic bug to fix in passing: `contracts.py` raises
  "bare names are not allowed in contracts; use `pr.<parameter>`" —
  the correct form is `pr.var.<parameter>` (soon `pa.var.<parameter>`).
  Audit all user-facing `pr.` strings in errors/docstrings.

## Scope

### 1. `src/pyantt/`

- `__init__.py`: rename `pr` export → `pa` (`pa = _PrModule()`,
  `__all__`, `pa.contract = contract`, `_PrModule` default name `"pa"`,
  docstrings). Rename the `_Symbol` labels `"pr.var"`/`"pr.requires"`/
  `"pr.ensures"` → `"pa.*"` and audit every place those labels are
  compared or shown.
- `contracts.py`: update all `"pr.*"` literals in docstrings and error
  messages to `pa.*`; fix the misleading bare-name message to point at
  `pa.var.<parameter>`. Confirm `_is_pr`/`_is_var_ns`/`_translate_*`
  do no literal `"pr"` matching (they key off `ctx.pr_aliases`, which
  is name-agnostic — rename the context field to `module_aliases` or
  similar for clarity if cheap).
- `frontend.py`, `body.py`, `backend.py`, `ir.py`, `verify.py`,
  `cli.py`, `errors.py`, `loops.py`: remaining `pr.` mentions in
  comments/docstrings/errors.
- **No `pr` compatibility shim**: after the change, `import pyantt as
  pr` may still parse (the frontend accepts any alias), but nothing in
  the repo, docs or examples should use it; `pr.var.x` written under
  an `as pr` alias would still technically work because the alias is
  dynamic — that is acceptable and unavoidable without banning alias
  names, which is not worth it.

### 2. Tests and examples

- `tests/test_frontend.py`, `tests/test_e2e.py`: every
  `import pyantt as pr` → `as pa`, all `pr.` contract expressions →
  `pa.`.
- `examples/*.py`: same.

### 3. Docs in the pyantt repo

- `docs/subset.md` (contract surface §1, deltas),
  `docs/rattle-comparison.md`, `docs/architecture.md`, `README.md`,
  `AGENTS.md` — `pr.` → `pa.` throughout, including prose.

### 4. This workspace's plan docs

- `plans/expressiveness-handoff-pyantt-refinements-b3a3e4/*.md`
  (expressiveness docs): already migrated to `pa.*`; the rename plan
  itself keeps `pr` where it describes the old state.
- `plans/pyantt-6bf08b/` stage plans still say `pr.` — historical
  records of landed stages; leave them (they describe what was true
  at dispatch time) unless the user wants them rewritten too.

## Decisions

- Hard rename, no deprecation alias — 0.1.0 pre-release.
- Keep the strict rule: variables only via `pa.var.<name>` or
  `v = pa.var` aliases; no `pa.<param>` shorthand, matching today's
  behavior.
- The frontend's dynamic module-alias resolution stays as-is; `pa` is
  a convention, not a parser requirement.

## Verification

- `uv run pytest tests/test_frontend.py -q` and full `uv run pytest
  tests/ -q` in the pyantt checkout.
- `uv run pyantt check examples/increment.py` end-to-end.
- `grep -rn 'pr\.' src tests examples docs README.md AGENTS.md`
  returns only intentional leftovers (e.g., comments explaining the
  rename).
