import Mathlib

set_option autoImplicit false
noncomputable section
namespace w837530.v821721
open Complex MvPolynomial
theorem w479638 {κ : Type} [Fintype κ] {L : MvPolynomial κ ℂ} {k : ℕ} (h : L.IsHomogeneous k) (s : ℂ) (v : κ → ℂ) :
    eval (s • v) L = s ^ k * eval v L := by
  rw [eval_eq', eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have : ∑ i, d i = k := by
    rw [← h (mem_support_iff.1 hd), Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]; simp
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, this]; ring

theorem v807956 {σ τ : Type} {h : MvPolynomial σ ℂ} {ψ : (σ → ℂ) → τ → ℂ}
    (H : ∀ o, ∃ (N : ℕ) (R : MvPolynomial σ ℂ), ∀ z, eval z h ≠ 0 → eval z R = eval z h ^ N * ψ z o) (P : MvPolynomial τ ℂ) :
    ∃ (N : ℕ) (R : MvPolynomial σ ℂ), ∀ z, eval z h ≠ 0 → eval z R = eval z h ^ N * eval (ψ z) P := by
  induction P using MvPolynomial.induction_on with
  | C a => exact ⟨0, C a, fun _ _ => by simp⟩
  | add p q a b =>
    obtain ⟨⟨N, R, a⟩, N', R', b⟩ := And.intro a b
    exact ⟨N + N', R * h ^ N' + R' * h ^ N, fun z n => by simp only [map_add, map_mul, map_pow, a z n, b z n]; ring⟩
  | mul_X p o a =>
    obtain ⟨⟨N, R, a⟩, N', R', b⟩ := And.intro a (H o)
    exact ⟨N + N', R * R', fun z n => by simp only [map_mul, eval_X, a z n, b z n]; ring⟩
theorem w387021 {κ : Type} [Fintype κ] {L : MvPolynomial κ ℂ} {k : ℕ} (h : L.IsHomogeneous k) : ∃ C : ℝ, ∀ v, ‖eval v L‖ ≤ C * ‖v‖ ^ k :=
  ((isCompact_closedBall (0 : κ → ℂ) 1).exists_bound_of_continuousOn L.continuous_eval.continuousOn).imp fun C c v => by
    have e : v = (‖v‖ : ℂ) • (‖v‖ : ℂ)⁻¹ • v := by
      rcases eq_or_ne v 0 with rfl | n
      exacts [by simp, (smul_inv_smul₀ (by simpa using n) v).symm]
    conv_lhs => rw [e, w479638 h, norm_mul, norm_pow, norm_real, norm_norm, mul_comm]
    exact mul_le_mul_of_nonneg_right (c _ (by simpa [norm_smul] using inv_mul_le_one)) (by positivity)

theorem v952775 {v J A T Y γ c C C' : ℝ} {x q j a : ℕ} (p : 0 ≤ A) (p' : 0 ≤ T) (w847787 : J ≠ 0) (h0 : v ^ 2 * (Y * γ ^ q) = c)
    (h1 : 1 ≤ C * (A ^ 4 * Y)) (h2 : 1 ≤ C' * (T ^ (2 * a) * (J ^ 2 * γ ^ j))) :
    v ^ (x * j) / J ^ (q * x) ≤ √((c * C) ^ (x * j) * C' ^ (q * x)) * (A ^ (2 * (x * j)) * T ^ (a * (q * x))) := by
  rw [← Real.sqrt_sq (show 0 ≤ A ^ _ * T ^ _ by positivity), ← Real.sqrt_mul' _ (sq_nonneg _)]
  refine (le_abs_self _).trans (Real.abs_le_sqrt ((le_mul_of_one_le_right (sq_nonneg _)
    (one_le_mul_of_one_le_of_one_le (one_le_pow₀ h1 (n := x * j)) (one_le_pow₀ h2 (n := q * x)))).trans_eq ?_))
  rw [← h0, div_pow, div_mul_eq_mul_div, div_eq_iff (pow_ne_zero _ (pow_ne_zero _ w847787))]
  ring
theorem w567960 {κ κ' : Type} [Fintype κ] [Fintype κ'] (u : κ → ℂ) (v : κ' → ℂ) : ‖u‖ * ‖v‖ ≤ ‖fun i : κ × κ' => u i.1 * v i.2‖ := by
  rw [← norm_norm u, ← norm_smul]
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun j => ?_
  rw [Pi.smul_apply, norm_smul, norm_norm, mul_comm, ← norm_smul]
  exact (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => (congrArg _ (mul_comm _ _)).trans_le
    (norm_le_pi_norm (fun i : κ × κ' => u i.1 * v i.2) (i, j))
end w837530.v821721
