module
public import P.M33057
public import P.M51880
public import P.M47972

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace w883580.Field.v690086
open w357961 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def w228578 {h : v166225 L} (ν : h.v001272) (y : h.W.M.F) : ℝ :=
  ∑ p ∈ ν.supp, h.w866283 p * (h.v485645 p).b y (ν.n p)

end w883580.Field.v690086
