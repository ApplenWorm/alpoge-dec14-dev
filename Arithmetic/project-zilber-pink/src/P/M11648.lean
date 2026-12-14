import P.M24368

set_option autoImplicit false
noncomputable section
namespace w581521.w632733.H
open MvPolynomial W V K
open w703024 (w048350)

def w806778 (e c : ℕ) : Prop := ∀ (r Q Q₁ w ν : ℕ) (B : ℝ) (t x : Fin e → ℂ) δ (b : Fin r → ℂ) (F : Subfield ℂ) (E : IntermediateField F ℂ)
  (q : Fin e → MvPolynomial (Fin e) w048350) (g : ℂ), Dual t δ → F = v457408 t ⊔ .closure (.range b) → (∀ i, w816339 Q t (b i)) → FiniteDimensional F E →
  IsGalois F E → Module.finrank F E ∣ ν → (∀ j, x j ∈ E ∧ w816339 Q₁ t (x j) ∧ w337609 x (q j) ≠ 0 ∧ (q j).totalDegree ≤ Q ∧
    ∀ i, j < i → (q j).degreeOf i = 0) → w435135 q x B w g →
    (∀ O, w926680.w043453 t O → ((ν * Q.factorial ^ (r + 1)) ^ (e * w) : ℕ) * (g * (Matrix.of fun i j => δ i (x j)).det ^ w) ∈ O) ∧
      w953472 t 2 (Real.exp B * (Q + Q₁ + 2) ^ (c * w)) (g * (Matrix.of fun i j => δ i (x j)).det ^ w)

end w581521.w632733.H
