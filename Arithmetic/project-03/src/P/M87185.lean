module
public import P.M24046
public import P.M53600

@[expose] public section

noncomputable section

open Polynomial
open scoped Polynomial.Bivariate

namespace w439130.w250134

theorem w206672 {Ω : Type} (F : Ω → Type) [∀ o, Field (F o)] [∀ o, NumberField (F o)] (H : Ω → ℝ)
    (k : Ω → Type) [∀ o, Field (k o)] [∀ o, Algebra (F o) (k o)] :
    v140110 fun o => (algebraMap (F o) (k o)).comp (w314732.v080867 (F := F) (H := H) o) := by
  refine ⟨fun b hb => ?_, fun m n _ _ M b h => ?_, fun m n _ _ M c γ _ l hγ hl => ?_⟩
  · apply Subtype.ext
    funext o
    have := hb o
    rw [RingHom.comp_apply, map_eq_zero] at this
    exact this.trans (map_zero (w314732.v080867 (F := F) (H := H) o)).symm
  · exact w314732.w159921 M b k h
  · exact w314732.w546116 M k c γ hγ l hl

end w439130.w250134
