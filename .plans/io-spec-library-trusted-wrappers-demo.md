<!-- project: pyantt -->

# IO spec library: trusted wrappers + demo

# IO spec library and trusted wrappers

## Goal

Let `@pa.contract` functions use basic I/O (file read/write, stdin/stdout)
while staying verifiable: each I/O primitive is a wrapper whose behavior is
specified by a hand-written `.antt` library and *trusted*, not proven.

## Design

- New bundled spec library (e.g. `examples/io_specs/` or a shared
  `pa-io` antt lib) declaring propositions for each wrapper:
  `read_file(path) -> Option<String>`-style specs expressing
  success/failure and content properties, `write_file`, `print_line`,
  `read_line` as needed for the demo.
- Wrappers are ordinary Python functions annotated so the frontend
  accepts them; their *specs* live in `.antt` and are referenced from
  caller contracts via the existing `pa.antt(path, decl)` escape hatch
  (or `@pa.lemma` with `proof="file.antt#decl"` where a proof-shaped
  entry is needed).
- The wrapper implementations are never verified — pyantt only parses
  ASTs. Their specs are trusted axioms; document this loudly in
  `docs/subset.md` (new section) and in the demo docstring. Wrong spec
  ⇒ everything depending on it verifies anyway; same trust model as
  Rattle's unconfined/IO contracts.
- Verification of callers uses the existing manual channel:
  `check --project` + `--allow-holes`/`--allow-axioms`/`--goals` where
  needed. Strict `check` remains the gate for the pure parts.

## Demo

`examples/io_demo.py`: a `@pa.contract` function that reads a file via
the wrapper and transforms its content (e.g. line count, uppercase),
with requires/ensures expressed through the IO specs; plus the pytest
runtime test proving the wrapper actually does real I/O (the test is
outside the verifier — it checks the trusted base, not the proof).

## Out of scope (deferred)

- `with` / context-manager desugaring — user writes explicit
  open/read/close calls through wrappers for now; a `with` lowering
  pass is a separate frontend feature.
- Modeling I/O effects inside AnTT (state/heap encoding) — the trusted
  spec approach is deliberately weaker and simpler.
- `try`/`except` — unchanged, still rejected outside `-> T | None`.

## Steps

1. Spike: confirm `pa.antt` can reference a lib declaring IO specs and
   that a caller spec verifies under `--allow-axioms`/`--allow-holes`.
2. Author `io` spec library + `Lib.antt`/`pub mod` skeleton following
   `examples/specs/`.
3. Write wrappers + `examples/io_demo.py` + runtime pytest.
4. Document the trusted-spec pattern in `docs/subset.md`.
5. `uv run pytest tests/ -q` stays green; add e2e coverage for the demo
   if antt is available.


## Status: done

- **Step 1 (spike)**: `pa.antt` + a `?`-holed lib oracle + a wrapper
  `tactics=pa.tactics(term="?trusted_read_file")` verify under
  `--allow-holes`; strict check refuses the hole. Learned the tactic
  shapes the hard way: `grind` consumes a `⊎`-of-`×`-of-`≡` hypothesis
  but not `×`-of-implications or pair `≡`; `pa.antt` refs are
  PROP-sorted (term-level decls need a `…_as` prop wrapper); lib decl
  names must not collide with generated `<fn>_spec` theorems; a lib
  module can't share its library's name (`io.io` refused).
- **Step 2**: `examples/io_specs/` — lib `io`, `src/Lib.antt` (`pub mod
  specs`), `src/specs.antt`: holed `file_at` oracle, `read_ok`,
  `newline_count` (foldr-shaped to match the `for` lowering),
  `counts_as`, `counted_ok`. `examples/io_specs/lib` symlink is
  auto-created by `_ensure_lib_mounts` and gitignored.
- **Step 3**: `examples/io_demo.py` — `read_file` (trusted,
  `tuple[bool, list[int]]` — bodies can't extract `Option` payloads),
  `count_nl` + `count_lines` (proven via `grind` + `unfolds`), real
  `_read_file_impl` in a plain `def` installed by rebinding.
  `tests/test_io_demo.py` (5 runtime cases: real bytes, missing file,
  counts). `list[int]` not `str` for content — `str` iterates as str at
  runtime vs `ℤ` in the model; the runtime test caught it.
- **Step 4**: docs/subset.md — new "Trusted wrappers — I/O via admitted
  specs" section; AGENTS.md `pa.antt` bullet extended.
- **Step 5**: `uv run pytest tests/ -q` — 662 passed; e2e coverage in
  `test_e2e.py` (allow-holes green + strict refusal).
