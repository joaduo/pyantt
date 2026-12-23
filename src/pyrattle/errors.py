"""PyRattle error type carrying Python source locations."""

from __future__ import annotations

from dataclasses import dataclass


@dataclass(frozen=True)
class Loc:
    """A source position (1-based line, 0-based UTF-8 byte column, like `ast`)."""

    line: int
    col: int
    end_line: int | None = None
    end_col: int | None = None

    @classmethod
    def from_node(cls, node) -> "Loc":
        return cls(
            line=getattr(node, "lineno", 0),
            col=getattr(node, "col_offset", 0),
            end_line=getattr(node, "end_lineno", None),
            end_col=getattr(node, "end_col_offset", None),
        )


class PyrattleError(Exception):
    """A static error in the analyzed Python source."""

    def __init__(self, message: str, loc: Loc | None = None) -> None:
        self.message = message
        self.loc = loc
        if loc is not None and loc.line:
            super().__init__(f"{loc.line}:{loc.col + 1}: {message}")
        else:
            super().__init__(message)
