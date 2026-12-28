<!-- project: pyantt -->

**Status: completed** — `pa.antt(path, decl)(args…)` lands in
requires/ensures (contract position only; body position skipped — a
body decl's result sort is unknowable from Python, and body calls fail
cleanly with "only calls to same-module @pyantt.contract functions are
supported"). Verified: `uv run pytest tests/ -q` (227 pass),
`uv run pyantt check examples/external_antt.py` green.

# Stage E1 — pa.antt escape hatch for external .antt decls

# Stage E1 — `pa.antt` escape hatch for external `.antt` declarations

## Context

PyAnTT lowers `@pa.contract` functions to AnTT specs. Today every
spec must be generated from Python; there is no way to reference a
hand-written `.antt` declaration. Rattle's whole model is
`specs/*.antt` + `proofs/*.antt` files mounted into a project — this
stage adds the Python-side escape hatch that unlocks it.

Design source: `plans/expressiveness-handoff-pyantt-refinements-b3a3e4/expressiveness-proposals.md`
§"Cross-cutting proposal" and option C rows throughout.

## Syntax

```python
import pyantt as pa

@pa.contract(
    requires=pa.antt("specs/root.antt", "root_pre")(pa.var.a, pa.var.b),
    ensures=pa.antt("specs/root.antt", "root_spec")(pa.var.a, pa.var.b, pa.var.result),
)
def root(a: float, b: float) -> float:
    ...
```

`pa.antt(path, decl)` returns a callable; calling it with contract
expressions emits `decl arg1 arg2 …` verbatim as a PROP (contract
position) or term (body position, for value-returning decls / ghost
computations). Path is relative to the checked file's directory.

## Implementation notes

- `pa.antt` must be a `_Symbol`-compatible runtime placeholder (like
  `pa.var`) so decorator args evaluate without crashing at import.
- Contract AST: new node kind (e.g. `antt_ref`) carrying
  `(path, decl, args)`; `contracts.py` `_translate_call` recognizes
  the `pa.antt(...)` call shape and produces the node.
- `frontend.py`: collect referenced `(path, decl)` pairs per module;
  resolve paths relative to source file; record mounts.
- `backend.py`: emit the decl reference text verbatim; extend
  `antt-project.json` generation to mount each referenced `.antt`
  file (or its containing project dir) so `antt check` sees it.
  Follow how `backend._find_ieee` / existing mounts work.
- Bodies: same mechanism for value-level references if cheap;
  contract position is the priority.
- Errors: missing file / missing decl should surface as a clear
  PyanttError at emit time where possible (decl existence may only be
  checkable by `antt check` — that's acceptable).

## Decisions

- Path granularity: mount the referenced file's project (the
  `antt-project.json` that governs it) rather than the single file,
  so its sibling imports resolve — mirror the `--project` overlay
  behavior. Verify against the bundled lib layout.
- Name collisions: emitted reference uses the decl name as written;
  document that the `.antt` file must export `pub` decls.

## Tests

- Unit (`test_frontend.py`): `pa.antt` parses in requires/ensures,
  produces the right IR node, rejects non-literal path/decl.
- E2E (`test_e2e.py`): a fixture `.py` + hand-written `.antt` spec
  that verifies; and one that fails when the decl is absent.

## Verification

`uv run pytest tests/ -q`; `uv run pyantt check` on the new example.

