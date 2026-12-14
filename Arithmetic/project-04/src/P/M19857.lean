import Mathlib

namespace w439130.w772194.w438592.w829726.w868063

open Finset

theorem w648810 {n : ℕ} (M : MvPolynomial (Fin n) ℂ) :
    ∃ (C : ℝ) (k : ℕ), 0 ≤ C ∧ ∀ ξ : Fin n → ℂ, ‖MvPolynomial.eval ξ M‖ ≤ C * (1 + ‖ξ‖) ^ k := by
  induction M using MvPolynomial.induction_on with
  | C c => exact ⟨‖c‖, 0, norm_nonneg _, fun ξ => by simp⟩
  | add p q hp hq =>
    obtain ⟨C₁, k₁, hC₁, h₁⟩ := hp
    obtain ⟨C₂, k₂, hC₂, h₂⟩ := hq
    refine ⟨C₁ + C₂, k₁ + k₂, add_nonneg hC₁ hC₂, fun ξ => ?_⟩
    have hx : (1 : ℝ) ≤ 1 + ‖ξ‖ := le_add_of_nonneg_right (norm_nonneg _)
    have e₁ : (1 + ‖ξ‖) ^ k₁ ≤ (1 + ‖ξ‖) ^ (k₁ + k₂) := pow_le_pow_right₀ hx (Nat.le_add_right _ _)
    have e₂ : (1 + ‖ξ‖) ^ k₂ ≤ (1 + ‖ξ‖) ^ (k₁ + k₂) := pow_le_pow_right₀ hx (Nat.le_add_left _ _)
    calc ‖MvPolynomial.eval ξ (p + q)‖ ≤ ‖MvPolynomial.eval ξ p‖ + ‖MvPolynomial.eval ξ q‖ := by
          rw [map_add]; exact norm_add_le _ _
      _ ≤ C₁ * (1 + ‖ξ‖) ^ k₁ + C₂ * (1 + ‖ξ‖) ^ k₂ := add_le_add (h₁ ξ) (h₂ ξ)
      _ ≤ C₁ * (1 + ‖ξ‖) ^ (k₁ + k₂) + C₂ * (1 + ‖ξ‖) ^ (k₁ + k₂) :=
          add_le_add (mul_le_mul_of_nonneg_left e₁ hC₁) (mul_le_mul_of_nonneg_left e₂ hC₂)
      _ = (C₁ + C₂) * (1 + ‖ξ‖) ^ (k₁ + k₂) := by ring
  | mul_X p i hp =>
    obtain ⟨C, k, hC, h⟩ := hp
    refine ⟨C, k + 1, hC, fun ξ => ?_⟩
    have hi : ‖ξ i‖ ≤ 1 + ‖ξ‖ := (norm_le_pi_norm ξ i).trans (le_add_of_nonneg_left zero_le_one)
    calc ‖MvPolynomial.eval ξ (p * MvPolynomial.X i)‖ = ‖MvPolynomial.eval ξ p‖ * ‖ξ i‖ := by
          simp
      _ ≤ C * (1 + ‖ξ‖) ^ k * (1 + ‖ξ‖) :=
          mul_le_mul (h ξ) hi (norm_nonneg _) (mul_nonneg hC (pow_nonneg (by positivity) _))
      _ = C * (1 + ‖ξ‖) ^ (k + 1) := by ring

theorem w644810 {n : ℕ} (M : MvPolynomial (Fin n) ℂ) :
    ∃ (C : ℝ) (k : ℕ), ∀ ξ : Fin n → ℂ, ‖MvPolynomial.eval ξ M‖ ≤ C * (1 + ‖ξ‖) ^ k := by
  obtain ⟨C, k, -, h⟩ := w648810 M
  exact ⟨C, k, h⟩

theorem w247572 {n : ℕ} (M : MvPolynomial (Fin n) ℂ) :
    Differentiable ℂ fun ξ : Fin n → ℂ => MvPolynomial.eval ξ M := by
  induction M using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq =>
    intro ξ
    simp only [map_add]
    exact (hp ξ).add (hq ξ)
  | mul_X p i hp =>
    intro ξ
    simp only [map_mul, MvPolynomial.eval_X]
    exact (hp ξ).mul (differentiableAt_apply i ξ)

theorem w324537 {n : ℕ} (M : Polynomial (MvPolynomial (Fin n) ℂ)) :
    ∃ (C : ℝ) (k : ℕ), ∀ (ξ : Fin n → ℂ) (s : ℂ),
      ‖M.eval₂ (MvPolynomial.eval ξ) s‖ ≤ C * (1 + ‖ξ‖) ^ k * (1 + ‖s‖) ^ k := by
  choose c m hc hm using fun i => w648810 (M.coeff i)
  set N := ∑ i ∈ range (M.natDegree + 1), m i + M.natDegree
  refine ⟨∑ i ∈ range (M.natDegree + 1), c i, N, fun ξ s => ?_⟩
  have hx : (1 : ℝ) ≤ 1 + ‖ξ‖ := le_add_of_nonneg_right (norm_nonneg _)
  have hy : (1 : ℝ) ≤ 1 + ‖s‖ := le_add_of_nonneg_right (norm_nonneg _)
  rw [Polynomial.eval₂_eq_sum_range, Finset.sum_mul, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
  have hmi : m i ≤ N := (Finset.single_le_sum (fun j _ => Nat.zero_le (m j)) hi).trans (Nat.le_add_right _ _)
  have w999028 : i ≤ N := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)).trans (Nat.le_add_left _ _)
  have hs : ‖s‖ ^ i ≤ (1 + ‖s‖) ^ N :=
    (pow_le_pow_left₀ (norm_nonneg _) (le_add_of_nonneg_left zero_le_one) i).trans (pow_le_pow_right₀ hy w999028)
  rw [norm_mul, norm_pow]
  calc ‖MvPolynomial.eval ξ (M.coeff i)‖ * ‖s‖ ^ i ≤ (c i * (1 + ‖ξ‖) ^ m i) * (1 + ‖s‖) ^ N :=
        mul_le_mul (hm i ξ) hs (by positivity) (mul_nonneg (hc i) (by positivity))
    _ ≤ c i * (1 + ‖ξ‖) ^ N * (1 + ‖s‖) ^ N := by
        gcongr
        exact hc i

theorem w896297 {n : ℕ} (M : Polynomial (MvPolynomial (Fin n) ℂ)) {t : (Fin n → ℂ) → ℂ}
    {y : Fin n → ℂ} (ht : DifferentiableAt ℂ t y) :
    DifferentiableAt ℂ (fun ξ => M.eval₂ (MvPolynomial.eval ξ) (t ξ)) y := by
  simp_rw [Polynomial.eval₂_eq_sum_range]
  exact DifferentiableAt.fun_sum fun i _ => ((w247572 (M.coeff i)) y).mul (ht.pow i)

end w439130.w772194.w438592.w829726.w868063
