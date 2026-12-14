import P.M26280

noncomputable section
namespace w439130.w078010
open NumberField Module w439130.V w439130.V.v817492 w439130.w906888 w439130.w906888.w487073 w439130.v274497
open w351061 (ht w647290)

def w891780 (r n C B : ℕ) : Prop := ∀ (k F : Type) [Field k] [NumberField k] [Field F]
  [NumberField F]
  [Algebra k F], finrank k F = r → ∀ x : F, x ≠ 0 → x ≠ 1 →
    ht x ≤ (1 + 1 / ((n : ℝ) + 1)) * (w647290 x + Real.log |(discr F : ℝ)| / finrank ℚ F) + C *
      w067547 B k

def w558521 : Prop := ∀ r n : ℕ,
  w891780 r n (2 ^ 2 ^ ((r + 3).factorial ^ 160 * (n + 2) ^ 2))
    (2 ^ ((r + 3).factorial ^ 160 * (n + 2) ^ 2))

def w377180 : Prop := w155274 → w575420 → w634614 → (∀ d, w336088 d (v538031 d
  3)) →
  w111832 → w151413 → w558521

theorem w466731 (h : w558521) : w754962 := fun d n F _ _ hF x h₀ h₁ => by
  have := h d n ℚ F hF x h₀ h₁
  rw [hF] at this
  simpa [w067547, w836812, discr_rat] using this

end w439130.w078010
