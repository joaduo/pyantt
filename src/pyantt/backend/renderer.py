"""`_Renderer`: the mixin composition — every method that emits `.antt`
text lives on one of the concern mixins.
"""

from __future__ import annotations

from .expr import _ExprMixin
from .fns import _FnMixin
from .loops import _LoopMixin
from .proofs import _ProofMixin
from .ratproofs import _RatMixin
from .specs import _SpecMixin


class _Renderer(
    _ExprMixin, _SpecMixin, _LoopMixin, _FnMixin, _ProofMixin, _RatMixin
):
    ctx = None
