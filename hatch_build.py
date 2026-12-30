"""Hatch build hooks for PyAnTT.

Two environment-driven behaviors, so one source tree produces every
artifact:

- **Distribution overrides** (metadata hook): `PYANTT_DIST_NAME` renames
  the distribution (`pyantt` → e.g. `pyantt-rolling`) and
  `PYANTT_VERSION` overrides the `__init__.py` version — that is how CI
  emits the rolling channel from the same checkout.
- **Vendored antt payload** (build hook): with `PYANTT_NATIVE_DIR`
  pointing at a staged `lib/` + `bin/antt` tree (produced by
  `scripts/stage_native.py`), the wheel force-includes it at
  `pyantt/_native/` and takes the platform tag `PYANTT_WHEEL_TAG`
  (e.g. `py3-none-macosx_11_0_arm64`, `py3-none-manylinux_2_28_x86_64`).
  A libs-only payload (`lib/` + `REVISION`, no `bin/` — stage_native.py
  `--libs-only`) is also accepted and stays a pure `py3-none-any`:
  `emit` works out of the box, `check` still needs a user antt.
  Without the env vars the wheel stays a pure `py3-none-any`.
"""

from __future__ import annotations

import os
from pathlib import Path
from typing import Any

from hatchling.builders.hooks.plugin.interface import BuildHookInterface
from hatchling.metadata.plugin.interface import MetadataHookInterface


class DistMetadataHook(MetadataHookInterface):
    PLUGIN_NAME = "pyantt"

    def update(self, metadata: dict[str, Any]) -> None:
        if name := os.environ.get("PYANTT_DIST_NAME"):
            metadata["name"] = name
        if version := os.environ.get("PYANTT_VERSION"):
            metadata["version"] = version


class NativeWheelHook(BuildHookInterface):
    PLUGIN_NAME = "pyantt"

    def initialize(self, version: str, build_data: dict[str, Any]) -> None:
        if self.target_name != "wheel":
            return
        native = os.environ.get("PYANTT_NATIVE_DIR")
        if not native:
            return
        src = Path(native)
        if not (src / "lib" / "antt-project.json").is_file():
            raise OSError(
                f"PYANTT_NATIVE_DIR={native} is not a staged antt payload "
                "(expected lib/antt-project.json — stage one with "
                "scripts/stage_native.py)"
            )
        if not (src / "bin" / "antt").is_file():
            # Libs-only payload: pure wheel — `emit` works, `check`
            # needs a user-supplied antt binary.
            build_data["force_include"][str(src.resolve())] = "pyantt/_native"
            return
        tag = os.environ.get("PYANTT_WHEEL_TAG")
        if not tag:
            raise OSError(
                "PYANTT_NATIVE_DIR carries bin/antt, so the wheel needs a "
                "platform tag: set PYANTT_WHEEL_TAG (e.g. "
                "py3-none-macosx_11_0_arm64, py3-none-manylinux_2_28_x86_64)"
            )
        build_data["force_include"][str(src.resolve())] = "pyantt/_native"
        build_data["pure_python"] = False
        build_data["tag"] = tag
