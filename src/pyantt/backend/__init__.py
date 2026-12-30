"""AnTT backend: render verification IR to `.antt` files and an
`antt-project.json`, producing a checkable AnTT library.

Layout written under the output directory::

    antt-project.json
    src/Lib.antt        -- `pub mod <module>` per Python file
    src/<module>.antt   -- definitions and specs
"""

from .project import render_project

__all__ = ["render_project"]
