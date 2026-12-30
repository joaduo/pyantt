"""`_Renderer`: the mixin composition — every method that emits `.antt`
text lives on one of the concern mixins.
"""

from __future__ import annotations

from .expr import _ExprMixin
from .fns import _FnMixin
from .loops import _LoopMixin
from .names import _RenderCtx
from .proofs import _ProofMixin
from .ratproofs import _RatMixin
from .specs import _SpecMixin


class _Renderer(
    _ExprMixin, _SpecMixin, _LoopMixin, _FnMixin, _ProofMixin, _RatMixin
):
    ctx: _RenderCtx | None = None
