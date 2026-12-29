<!-- project: pyantt -->

# Gap: hand-written antt lib interoperability (minor findings)

## Context

Minor findings from the auth PoC (`pyantt-programs/docs/poc-auth.md`):

1. **`std.List.length` vs `native.List.length` mismatch** — hand-written
   spec libraries hit a `ℕ`-sorted length mismatch depending on which
   List library the decl comes from; generated code and hand libs
   disagree on the length function's sort.
2. **`pa.antt` decls can't be re-named in `unfolding` lines** — the
   generated spec's `unfolding` line names the referenced decl
   verbatim; if the lib decl name collides or needs aliasing there is
   no surface for it (related to the earlier "lib decl names can't
   collide with generated `<fn>_spec`s" learning).

## Goal

Smooth the hand-written-library path so `pa.antt`-referenced specs
behave predictably: consistent length vocabulary and a way to control
how external decls appear on `unfolding` lines.

## Steps

1. ~~Reproduce both findings minimally against `examples/specs` /
   `examples/io_specs` style libs; pin down whether the length issue
   is a mount/name-resolution problem or a genuine sort mismatch in
   emitted decls.~~ Done — genuine sort mismatch in the *hand lib*:
   `std.List.length` returns `std.Nat.ℕ`, `of_nat` wants
   `Prim.Native.Nat.ℕ` (`TypeMismatch` at lib check). Generated code
   already uses `native.List.length` consistently — not a backend
   emission bug. Finding 2 reproduced twice over: same decl name in
   two mounted libs → `Scope: already brought in` at the `use` lines;
   mount-qualified `unfolds=` names bypassed the bare-name dedup →
   `Scope: named twice`.
2. ~~Length: pick one canonical length decl for hand libs (document +
   maybe a `pyantt` helper or docs note); if it's a backend emission
   bug, fix the emitted type/sort.~~ Done — documented the rule:
   counting/indexing vocabulary (`length`, `get_elem?`, `take`,
   `drop`, `set`, `lengths`, `elements`, `get_or`) comes from
   `native.List`; `native.Bridge`'s `to_ℕ`/`from_ℕ` convert. Pinned by
   `test_pa_antt_native_list_length_verifies`.
3. ~~Unfolding: decide the right surface — e.g. allow
   `pa.antt(path, decl, as_=name)` or auto-namespace external decls on
   the `unfolding` line — implement the smallest change in
   `contracts.py`/`backend.py`.~~ Done — `as_=` implemented
   (`AnttRef.asname`; `from <mod> use <decl> as <name>`; terms and
   `unfolding` see the alias) plus `unfolds=` dedup covering bare and
   mount-qualified spellings of already-referenced decls.
4. ~~Update `docs/subset.md` trusted-wrapper/`pa.antt` section and the
   auth PoC doc's findings list.~~ Done — `subset.md` `pa.antt`
   paragraph + trusted-wrappers bullet, `AGENTS.md` `pa.antt` bullet,
   `pyantt-programs/docs/poc-auth.md` findings 4–5 marked resolved.
5. ~~`uv run pytest tests/ -q` green + regression tests for both
   fixes.~~ Done — 669 passed; 4 frontend + 3 e2e tests added.

## Status

Completed.

## Notes

- Target repo: **pyantt**. Smaller than the other two gap plans —
  good candidate to land first or fold into whichever stage is
  dispatched next.
