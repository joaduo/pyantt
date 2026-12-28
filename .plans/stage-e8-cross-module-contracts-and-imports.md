<!-- project: pyantt -->

# Stage E8 — cross-module contracts and imports

Status: completed

## Design decisions (resolved)

- `call`/`specref` `value` becomes a `CalleeRef(module, name)` —
  `module` is the python dotted name relative to the checked root.
- Checked root: a directory arg is the root; file args contribute their
  parent; all roots must agree. Modules are `*.py` under the root;
  `sub/__init__.py` is module `sub`, a bare `sub/` a namespace package.
- Backend emits `use pyantt.<mod>` per foreign module and renders
  `mod.name` qualified refs; `f`/`f_spec` decls become `pub`.
  Antt module names flatten `sub.x` → `sub__x`.
- Rejections: circular imports, unresolvable import used, non-contract
  callee, calling a module, `from m import *`, `..` escaping root.
- Imports that don't resolve inside the root are only rejected *at use*;
  `pyantt`/`__future__`/`typing`/`dataclasses` stay unrecorded.

## Context

Decision (§11A, `expressiveness-decisions.md`): package-level checking
with `mod.func` references. Today calls only work within one module.
`pa.antt` external modules already work (E1); this stage makes
Python-to-Python cross-module contracts work.

## Syntax

```python
# ledger/core.py
@pa.contract(ensures=pa.var.result >= 0)
def balance(acc: Account) -> int: ...

# ledger/ops.py
from .core import balance

@pa.contract(ensures=pa.var.result >= pa.var.acc[0])
def withdraw(acc, amt):
    return balance(acc) - amt    # callee spec composed across modules
```

`pyantt check ledger/` (or `check ledger/ops.py` resolving the package)
walks imports; `from m import f` / `import m` resolve `m.f` as a
contract callee; contract expressions may reference `m.spec_name`
(E3 `@pa.spec` functions compose across modules once this lands).

## Implementation notes

- `frontend.py`: module-level import resolution — build a module
  table (path → parsed signatures) before the signature pass;
  `from x import y` binds `y` to `x.y`; `import x` binds `x` for
  `x.f` attribute calls.
- Cycle check must run across the whole import graph, not per file.
- `body.py`: `call` nodes gain a module qualifier; callee lookup
  resolves through the import table.
- `backend.py`: emit all modules into one `antt-project.json` —
  AnTT projects already support multi-module mounts; namespace
  emitted names (`core__balance` or proper module paths — pick what
  antt accepts; check how `pa.antt` mounts name their decls).
- `verify.py`/`cli.py`: `check` accepts a directory/package; resolve
  `__init__.py`, relative imports (`.core`), absolute imports within
  the checked root.
- Reject clearly: imports outside the checked root, circular imports
  (unless mutual-recursion stage E10 has landed — sequence
  accordingly), non-contract callees.
- Keep single-file behavior identical.

## Tests

- Unit: import binding, `mod.func` call IR, cross-module spec
  reference, rejection cases.
- E2E: two-file package where `ops.py` calls `core.py`'s contracted
  function and the composed spec verifies; a failing cross-module
  postcondition.
- Example package under `examples/`.

## Verification

`uv run pytest tests/ -q` green.

