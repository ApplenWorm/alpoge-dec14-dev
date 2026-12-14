module

public import P.M87576
public import P.M26091

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.w541013.w415458
open w357961 w357961.w080701 w903466 v767560 w883580 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w309317 {E : w541013 L} (F : E.w958371) (j : Fin F.M) :
    w369767 fun ω => (w876644 F j ω, fun k => F.w220291 k ω) := by
  exact w369767.w153800 F.w405995 fun xs : Fin F.M → w778835 E.w.D F.q₁ => fun d => (((xs j d).val : ℕ) : ZMod F.q)

end w920300.w541013.w415458

end
