import P.M41258
import P.M89794
import P.M31947
import P.M39189
import P.M69078

namespace w439130.w660845.w517469
open NumberField w906888 MvPolynomial

theorem w592858 : w118774 := by
  intro δ K _ _ i G H Ω _ _ x y hδ hH hgen
  classical
  obtain ⟨m, z, hm0, -, hz⟩ := w823639 K _ G.support fun w097175 => G.coeff w097175
  have w152520 : 0 ≤ H := (D.w991617.w091275 _).trans (hH 0)
  have hf : 1 ≤ w697787 K := w602543
  have h1 : (1 : ℝ) ≤ ((δ : ℝ) + 1) ^ 2 := one_le_pow₀ (le_add_of_nonneg_left (Nat.cast_nonneg δ))
  have hsum : ∑ w097175 ∈ G.support, w351061.ht (G.coeff w097175) ≤ ((δ : ℝ) + 1) ^ 2 * H := by
    refine (Finset.sum_le_card_nsmul _ _ H fun w097175 _ => hH w097175).trans ?_
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast w660845.w118774.w858546 G hδ) w152520
  have w734129 : ∀ w097175, (∑ n ∈ G.support, monomial n (z n)).coeff w097175 = if w097175 ∈ G.support then z w097175 else 0 := fun w097175 => by
    simp only [coeff_sum, coeff_monomial, Finset.sum_ite_eq']
  refine w660845.w118774.v537254 δ K i G Ω x y 1 le_rfl (H + w697787 K - 1) (by linarith) _ ?_ m hm0
    (∑ n ∈ G.support, monomial n (z n)) (MvPolynomial.ext _ _ fun w097175 => ?_) (fun w097175 => ?_) hδ hgen
  · rw [Nat.cast_one, mul_one, sub_add_cancel]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) δ]) (by norm_num))
      (by linarith)
  · rw [coeff_map, coeff_C_mul, w734129]
    split_ifs with h
    · exact (hz w097175 h).1
    · rw [notMem_support_iff.1 h, map_zero, mul_zero]
  · rw [w734129, Nat.cast_one, mul_one, sub_add_cancel]
    have h2 := mul_le_mul_of_nonneg_right h1 (zero_le_one.trans hf)
    have h3 := mul_nonneg (zero_le_one.trans h1) w152520
    split_ifs with h
    · exact (hz w097175 h).2.trans (by linarith)
    · simp only [map_zero, D.w991617.w016771, zero_le_one, max_eq_left, Real.log_one]
      linarith

end w439130.w660845.w517469
