module
public import P.M56757

@[expose] public section

noncomputable section
namespace w439130.w642147.Frame.w233111
open Polynomial NumberField Height Module

open Classical in
def w443222 : Prop := ∀ N M : ℕ, 1 ≤ N → 1 ≤ M → ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F]
  (b : Fin M → F), (w037055 b).Separable →
    (∑ᶠ w : FinitePlace F, if v407544 N (w037055 b) w then 0 else Real.log (Ideal.absNorm w.maximalIdeal.asIdeal)) ≤
      C * (∑ j, logHeight₁ (b j) + finrank ℚ F)

def w873387 : Prop := ∀ M N : ℕ, 1 ≤ N → ∃ C : ℝ, ∀ (F : Type) [Field F] [NumberField F] (b : Fin M → F)
  (t y : F), y ^ N = (w037055 b).eval t →
    logHeight₁ y ≤ M * logHeight₁ t + ∑ j, logHeight₁ (b j) + C * finrank ℚ F

end w439130.w642147.Frame.w233111
