import P.M42699

noncomputable section
open Matrix
open scoped InnerProductSpace
namespace w341306.w776185
namespace v132643
variable {r : ℕ} (Y Z : Matrix (Fin r) (Fin r) ℂ)
theorem w733006 : ‖v821038 Y‖ ^ 2 = ∑ i, ∑ j, ‖Y i j‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  rfl
theorem v015092 (β : Fin r → ℂ) : w142498 (Y *ᵥ β) ≤ ‖v821038 Y‖ ^ 2 * w142498 β := by
  rw [w733006, Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le_of_le _ fun j _ => norm_mul_le (Y i j) (β j)) 2).trans
    (Finset.sum_mul_sq_le_sq_mul_sq _ _ _)
theorem v345744 : ‖v821038 (Y * Z)‖ ^ 2 = ∑ j, w142498 (Y *ᵥ fun i => Z i j) := by
  rw [w733006, Finset.sum_comm]
  rfl
end v132643
open v132643

theorem w758197 : w211864 := fun r => by
  refine ⟨⟨fun Y Z e => Matrix.ext fun i j => congrArg (fun v : EuclideanSpace ℂ (Fin r × Fin r) => v (i, j)) e,
    fun v => ⟨Matrix.of fun i j => v (i, j), rfl⟩⟩, fun Y Z => ⟨?_, (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_,
    (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_, v132643.v345744 Y Z, v015092 Y, fun a h => ?_⟩⟩
  · rw [PiLp.inner_apply, Fintype.sum_prod_type, Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => mul_comm _ _
  · rw [v132643.v345744, mul_pow, w733006 Z, Finset.sum_comm, Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => v015092 Y _
  · rw [w733006, w733006, Finset.sum_comm]
    simp
  rcases r.eq_zero_or_pos with rfl | p
  · simp [Subsingleton.elim Y 0]
  have a0 := (norm_nonneg _).trans (h ⟨0, p⟩ ⟨0, p⟩)
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ((w733006 Y).trans_le ((Finset.sum_le_sum fun i _ =>
    Finset.sum_le_sum fun j _ => pow_le_pow_left₀ (norm_nonneg _) (h i j) 2).trans_eq ?_))
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

end w341306.w776185
