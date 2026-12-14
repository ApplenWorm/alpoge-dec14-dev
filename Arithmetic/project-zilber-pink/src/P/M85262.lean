import P.M37478
import P.M01923
import P.M82331

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace w581521.w209888.w417231
open Matrix Metric Polynomial
section
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {n : ℕ} {δ K K' : ℝ} {H H' A A' : E → w427199 n ℂ} {H₀ w408659 : w427199 n ℂ}
structure w889322 (δ K : ℝ) (H : E → w427199 n ℂ) (H₀ : w427199 n ℂ) (A : E → w427199 n ℂ) : Prop where
  w301269 : ∀ i j, DifferentiableOn ℂ (fun z => H z i j) (ball 0 δ)
  w236842 : 0 ≤ K ∧ ∀ z ∈ ball (0 : E) δ, ∀ i j, ‖H z i j‖ ≤ K
  zero : H 0 = H₀
  w107538 : ∀ w i j, HasDerivAt (fun s : ℂ => H (s • w) i j) (A w i j) 0
theorem w889322.const (K0 : 0 ≤ K) (h : ∀ i j, ‖H₀ i j‖ ≤ K) : w889322 δ K (fun _ : E => H₀) H₀ fun _ => 0 :=
  ⟨fun _ _ => differentiableOn_const _, ⟨K0, fun _ _ => h⟩, rfl, fun _ _ _ => hasDerivAt_const _ _⟩
theorem w889322.mul (h : w889322 δ K H H₀ A) (h' : w889322 δ K' H' w408659 A') :
    w889322 δ (n * K * K') (fun z => H z * H' z) (H₀ * w408659) fun w => A w * w408659 + H₀ * A' w := by
  have K0 := h.w236842.1
  have K1 := h'.w236842.1
  refine ⟨fun i j => ?_, ⟨by positivity, fun z hz i j => ?_⟩, by rw [h.zero, h'.zero], fun w i j => ?_⟩
  · simp only [mul_apply]
    exact DifferentiableOn.fun_sum fun k _ => (h.w301269 i k).mul (h'.w301269 k j)
  · have := (norm_le_pi_norm _ i).trans (w388355 K0 (h.w236842.2 z hz) fun k => H' z k j)
    rw [Fintype.card_fin] at this
    exact this.trans (mul_le_mul_of_nonneg_left ((pi_norm_le_iff_of_nonneg K1).2 fun k => h'.w236842.2 z hz k j) (by positivity))
  · simp only [mul_apply, Matrix.add_apply, ← Finset.sum_add_distrib]
    refine HasDerivAt.fun_sum fun k _ => ((h.w107538 w i k).mul (h'.w107538 w k j)).congr_deriv ?_
    simp only [zero_smul, h.zero, h'.zero]
theorem w889322.mono (h : w889322 δ K H H₀ A) (l : K ≤ K') : w889322 δ K' H H₀ A :=
  ⟨h.w301269, ⟨h.w236842.1.trans l, fun z hz i j => (h.w236842.2 z hz i j).trans l⟩, h.zero, h.w107538⟩
def v688623 (M : w427199 n ℂ) : Fin n → Fin n → ℂ := fun i j => M i j
theorem w889322.v460242 (h : w889322 δ K H H₀ A) (δ0 : 0 < δ) : DifferentiableOn ℂ (fun z => v688623 (H z)) (ball 0 δ) ∧
    (∀ z ∈ ball (0 : E) δ, ‖v688623 (H z) - v688623 H₀‖ ≤ 2 * K / δ * ‖z‖) ∧ ∀ w, fderiv ℂ (fun z => v688623 (H z)) 0 w = v688623 (A w) := by
  have d : DifferentiableOn ℂ (fun z => v688623 (H z)) (ball 0 δ) := differentiableOn_pi.2 fun i => differentiableOn_pi.2 (h.w301269 i)
  refine ⟨d, fun z hz => ?_, fun w => ?_⟩
  · have := w488675 δ0 d (fun z hz => (pi_norm_le_iff_of_nonneg h.w236842.1).2 fun i => (pi_norm_le_iff_of_nonneg h.w236842.1).2 (h.w236842.2 z hz i)) hz
    rwa [h.zero, sub_zero] at this
  have d1 : HasDerivAt (fun s : ℂ => s • w) w 0 := by simpa using (hasDerivAt_id (0 : ℂ)).smul_const w
  exact ((d.differentiableAt (ball_mem_nhds _ δ0)).hasFDerivAt.comp_hasDerivAt_of_eq 0 d1 (zero_smul ℂ w).symm).unique
    (hasDerivAt_pi.2 fun i => hasDerivAt_pi.2 (h.w107538 w i))
end

variable {p : ℤ[X]} {Y : ℕ} {T : ℝ}
theorem v604374 (p : ℤ[X]) : aeval (0 : ℂ) p = (p.coeff 0 : ℂ) := (coeff_zero_eq_aeval_zero' p).symm
theorem v799560 (p : ℤ[X]) : HasDerivAt (fun s : ℂ => aeval s p) (p.coeff 1 : ℂ) 0 :=
  (p.hasDerivAt_aeval 0).congr_deriv (by rw [v604374, coeff_derivative]; simp)
theorem w667911 (p : ℤ[X]) (z : ℚ) : ((aeval z p : ℚ) : ℂ) = aeval (z : ℂ) p := (aeval_algHom_apply (Rat.castHom ℂ).toIntAlgHom z p).symm
theorem w860943 (d : p.natDegree ≤ Y) (ν : ℕ) {Q : ℕ} (w828684 : 0 < Q) : ∃ k : ℤ, (k : ℚ) = Q ^ Y * aeval ((ν : ℚ) / Q) p := by
  refine ⟨∑ i ∈ Finset.range (Y + 1), p.coeff i * (ν ^ i * Q ^ (Y - i)), ?_⟩
  rw [aeval_eq_sum_range' (Nat.lt_succ_of_le d), Finset.mul_sum, Int.cast_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))
  have : (Q : ℚ) ≠ 0 := Nat.cast_ne_zero.2 w828684.ne'
  rw [Nat.add_sub_cancel_left, zsmul_eq_mul, pow_add, div_pow]
  push_cast
  field_simp
variable (h : p.natDegree ≤ Y ∧ ∀ i, |p.coeff i| ≤ Y) (hT : ((Y : ℝ) + 1) ^ 2 ≤ T)
include h hT
theorem w195577 {z : ℂ} (hz : ‖z‖ ≤ 1) : ‖aeval z p‖ ≤ T := by
  rw [aeval_eq_sum_range' (Nat.lt_succ_of_le h.1)]
  have := Finset.sum_le_card_nsmul (Finset.range (Y + 1)) (fun i => ‖p.coeff i • z ^ i‖) (Y + 1) fun i _ => by
    rw [zsmul_eq_mul, norm_mul, norm_pow, Complex.norm_intCast]
    exact (mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (norm_nonneg z) hz)).trans (by exact_mod_cast (h.2 i).trans (le_add_of_nonneg_right zero_le_one))
  rw [Finset.card_range, nsmul_eq_mul, Nat.cast_succ, ← sq] at this
  exact (norm_sum_le _ _).trans (this.trans hT)
theorem w378319 (p0 : p.eval 0 ≠ 0) {z : ℂ} (hz : ‖z‖ < (4 * T)⁻¹) : ‖z‖ ≤ 1 ∧ 1 / 2 ≤ ‖aeval z p‖ := by
  have T1 : 1 ≤ T := (one_le_pow₀ (le_add_of_nonneg_left Y.cast_nonneg)).trans hT
  have w617143 : ‖z‖ < 1 := hz.trans_le (inv_le_one_of_one_le₀ (by linarith))
  have k := w488675 (Ψ := fun s : ℂ => aeval s p) one_pos (p.differentiable_aeval).differentiableOn
    (fun z hz => w195577 h hT (mem_ball_zero_iff.1 hz).le) (mem_ball_zero_iff.2 w617143)
  have w456038 : 1 ≤ ‖aeval (0 : ℂ) p‖ := by
    rw [v604374, Complex.norm_intCast, coeff_zero_eq_eval_zero]; exact_mod_cast Int.one_le_abs p0
  have w475049 := norm_sub_norm_le (aeval (0 : ℂ) p) (aeval z p)
  rw [← mul_one (4 * T)⁻¹, lt_inv_mul_iff₀ (by linarith)] at hz
  rw [sub_zero, div_one, norm_sub_rev] at k
  exact ⟨w617143.le, by linarith⟩

end w581521.w209888.w417231
