module

public import P.M94985

@[expose] public section

namespace w439130.w611278.v160468

open Matrix

theorem w766174 : w204357 := by
  intro g n n' r ι B S R K J L A _ _ _ _ _ _ _ 𝒟 μ y β γ u N
  simp only [w194980.w428298.w774583]
  set w : Fin r → L → A := fun b => μ.v157218 y (𝒟.v690442 (μ.func (β b)))
  have h : (Matrix.of fun i j : Fin g ⊕ Fin r => Sum.elim (fun a => ∑ c, N c a • u c) w j (γ i)) =
      (Matrix.of fun i j : Fin g ⊕ Fin r => Sum.elim u w j (γ i)) * fromBlocks N 0 0 1 := by
    ext i (a | b)
    · simp [Matrix.mul_apply, Fintype.sum_sum_type, Finset.sum_apply, mul_comm]
    · simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]
  rw [h, det_mul, det_fromBlocks_zero₂₁, det_one, mul_one, mul_comm]

end w439130.w611278.v160468
