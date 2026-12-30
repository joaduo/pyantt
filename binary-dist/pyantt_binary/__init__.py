"""Local stand-in for the `pyantt-binary` payload distribution.

The real `pyantt-binary` wheels are built by `scripts/build_pybinary.py`
in CI (package.yml) and `scripts/release-macos-local.sh`, and published
to PyPI at release time. This stub exists so `uv lock`/`uv sync` can
resolve `pyantt[binary]` before the first publish — the root
pyproject's `[tool.uv.sources]` points the dependency here. It carries
no antt payload; on a dev machine the bundled `~/.local/share/pyantt`
provides the binary anyway.
"""
