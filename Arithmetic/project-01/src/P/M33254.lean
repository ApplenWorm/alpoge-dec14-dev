import Mathlib

set_option autoImplicit false
noncomputable section
open Topology Filter Metric
open Complex (I)
open scoped ContDiff Matrix

namespace w341306.w311204

def v601280 (f : ℝ → ℝ) (a : ℝ) : Prop := ∃ f', (∀ᶠ t in 𝓝 0, HasDerivAt f (f' t) t) ∧ HasDerivAt f' a 0

theorem v601280.add {f g : ℝ → ℝ} {a b : ℝ} : v601280 f a → v601280 g b → v601280 (f + g) (a + b) :=
  fun ⟨f', u, v⟩ ⟨g', u', v'⟩ => ⟨f' + g', (u.and u').mono fun _ h => h.1.add h.2, v.add v'⟩
theorem v601280.v121055 {f g : ℝ → ℝ} {a b : ℝ} : v601280 f a → v601280 g b → v601280 (f - g) (a - b) :=
  fun ⟨f', u, v⟩ ⟨g', u', v'⟩ => ⟨f' - g', (u.and u').mono fun _ h => h.1.sub h.2, v.sub v'⟩
theorem v601280.v479103 {f : ℝ → ℝ} {a : ℝ} (h : v601280 f a) (m : IsLocalMin f 0) : 0 ≤ a := by
  obtain ⟨f', u, v⟩ := h
  have e : deriv (deriv f) 0 = a := (EventuallyEq.deriv_eq (u.mono fun _ h => h.deriv)).trans v.deriv
  by_contra n
  have M := isLocalMax_of_deriv_deriv_neg (e.trans_lt (not_le.1 n)) m.deriv_eq_zero u.self_of_nhds.continuousAt
  have c : f =ᶠ[𝓝 0] fun _ => f 0 := (Eventually.and M m).mono fun _ h => le_antisymm h.1 h.2
  rw [c.deriv.deriv_eq] at e
  simp at e
  exact n e.le

theorem v430934 (n : ℕ) : (n : WithTop ℕ∞) ≤ ∞ := mod_cast le_top

theorem w974081 (c : ℝ) : v601280 (fun t => c * t ^ 2) (c * 2) :=
  ⟨fun t => c * (2 * t), Eventually.of_forall fun t => by simpa using (hasDerivAt_pow 2 t).const_mul c,
    by simpa using ((hasDerivAt_id (0 : ℝ)).const_mul 2).const_mul c⟩

theorem w390426 {h : ℂ → ℂ} {a : ℂ} (b : ℂ) {t : ℝ} (d : DifferentiableAt ℂ h (t * a)) :
    HasDerivAt (fun t : ℝ => (h (t * a) * b).re) (deriv h (t * a) * a * b).re t :=
  ((HasDerivAt.comp (t : ℂ) (h₂ := h) (h := fun s => s * a) d.hasDerivAt (hasDerivAt_mul_const a)).mul_const b).real_of_complex

theorem w317680 (a : ℂ) : Tendsto (fun t : ℝ => (t : ℂ) * a) (𝓝 0) (𝓝 0) :=
  (Complex.continuous_ofReal.mul continuous_const).tendsto' 0 0 (by simp)

theorem w152116 {h : ℂ → ℂ} (w877789 : AnalyticAt ℂ h 0) (a : ℂ) : v601280 (fun t => (h (t * a)).re) (deriv (deriv h) 0 * a * a).re := by
  refine ⟨fun t => (deriv h (t * a) * a).re, ((w317680 a).eventually w877789.eventually_analyticAt).mono fun t u => ?_, ?_⟩
  · simpa only [mul_one] using w390426 1 u.differentiableAt
  · have := w390426 (h := deriv h) (a := a) a (t := 0) (by simpa using w877789.deriv.differentiableAt)
    rwa [Complex.ofReal_zero, zero_mul] at this

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

theorem w010792 {ψ : E → ℝ} (hψ : ContDiff ℝ ∞ ψ) (y u : E) : v601280 (fun t => ψ (y + t • u)) (fderiv ℝ (fderiv ℝ ψ) y u u) := by
  have l : ∀ t : ℝ, HasDerivAt (fun t : ℝ => y + t • u) u t := fun t => by simpa using ((hasDerivAt_id t).smul_const u).const_add y
  refine ⟨fun t => fderiv ℝ ψ (y + t • u) u, Eventually.of_forall fun t =>
    (hψ.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t (l t), ?_⟩
  have := (((hψ.fderiv_right (m := 1) (v430934 2)).differentiable one_ne_zero _).hasFDerivAt.comp_hasDerivAt 0 (l 0)).clm_apply
    (hasDerivAt_const 0 u)
  simpa using this

theorem low {ψ : E → ℝ} (hψ : ContDiff ℝ ∞ ψ) (y v : E) {h : ℂ → ℂ} (w877789 : AnalyticAt ℂ h 0) {κ C : ℝ}
    (H : ∀ᶠ s : ℂ in 𝓝 0, ψ y - (h 0).re + κ * ‖s‖ ^ 2 - C * ‖s‖ ^ 3 ≤ ψ (y + s • v) - (h s).re) :
    κ ≤ (fderiv ℝ (fderiv ℝ ψ) y v v + fderiv ℝ (fderiv ℝ ψ) y (I • v) (I • v)) / 4 := by
  refine le_of_forall_lt_imp_le_of_dense fun κ' l => ?_
  have H' : ∀ᶠ s : ℂ in 𝓝 0, ψ y - (h 0).re + κ' * ‖s‖ ^ 2 ≤ ψ (y + s • v) - (h s).re := by
    have c : Tendsto (fun s : ℂ => C * ‖s‖) (𝓝 0) (𝓝 0) := (continuous_const.mul continuous_norm).tendsto' 0 0 (by simp)
    filter_upwards [H, c.eventually (eventually_lt_nhds (sub_pos.2 l))] with s u w
    nlinarith [mul_le_mul_of_nonneg_right w.le (sq_nonneg ‖s‖)]
  have := ((((w010792 hψ y v).v121055 (w152116 w877789 1)).add ((w010792 hψ y (I • v)).v121055 (w152116 w877789 I))).v121055 (w974081 (2 * κ'))).v479103 (by
    filter_upwards [(w317680 1).eventually H', (w317680 I).eventually H'] with t u w
    rw [mul_smul, Complex.coe_smul, norm_mul, Complex.norm_real, Real.norm_eq_abs] at u w
    rw [norm_one, mul_one, sq_abs, one_smul] at u
    rw [Complex.norm_I, mul_one, sq_abs] at w
    simp only [Pi.sub_apply, Pi.add_apply, zero_smul, add_zero, Complex.ofReal_zero, zero_mul]
    linarith)
  rw [mul_assoc _ I, Complex.I_mul_I, mul_one, mul_one, mul_neg_one, Complex.neg_re] at this
  linarith

theorem v479243 {Ψ : E → ℝ} {g : E → ℂ} {ψ : E → ℝ} (hψ : ContDiff ℝ ∞ ψ) {y : E} (v : E) (pos : ∀ z, 0 < Ψ z) (w412269 : AnalyticAt ℂ g y) (w586492 : g y ≠ 0)
    {κ C : ℝ} {h : ℂ → ℂ} (w877789 : AnalyticAt ℂ h 0) (e : Real.exp (h 0).re = Ψ (y + (0 : ℂ) • v))
    (H : ∀ᶠ s : ℂ in 𝓝 0, Real.exp ((h s).re + κ * ‖s - 0‖ ^ 2 - C * ‖s - 0‖ ^ 3) ≤ Ψ (y + s • v)) (m : IsLocalMax ((fun z => Real.log (Ψ z * ‖g z‖ ^ 2)) - ψ) y) :
    κ ≤ (fderiv ℝ (fderiv ℝ ψ) y v v + fderiv ℝ (fderiv ℝ ψ) y (I • v) (I • v)) / 4 := by
  have l : AnalyticAt ℂ (fun s : ℂ => y + s • v) 0 := by fun_prop
  have w702372 : y + (0 : ℂ) • v = y := by simp
  have t : Tendsto (fun s : ℂ => y + s • v) (𝓝 0) (𝓝 y) := by simpa using l.continuousAt.tendsto
  have a1 : AnalyticAt ℂ (fun s : ℂ => g (y + s • v) / g y) 0 := (w412269.comp_of_eq l w702372).div analyticAt_const w586492
  have a2 := a1.clog (by simp [w586492])
  refine low hψ y v (h := fun s => h s + (Complex.log (g (y + s • v) / g y) + Complex.log (g (y + s • v) / g y))) (w877789.add (a2.add a2)) (C := C) ?_
  filter_upwards [H, t.eventually m, t.eventually (w412269.continuousAt.eventually_ne w586492)] with s u w n
  have q : ∀ z, g z ≠ 0 → Real.log (Ψ z * ‖g z‖ ^ 2) = Real.log (Ψ z) + 2 * Real.log ‖g z‖ := fun z h => by
    rw [Real.log_mul (pos z).ne' (pow_ne_zero _ (norm_ne_zero_iff.2 h)), Real.log_pow, Nat.cast_ofNat]
  have u' := (Real.le_log_iff_exp_le (pos _)).2 u
  have e' : Real.log (Ψ y) = (h 0).re := by
    rw [← Real.log_exp (h 0).re, e]
    simp
  simp only [Pi.sub_apply, q _ n, q _ w586492] at w
  simp only [sub_zero] at u'
  simp only [w702372, div_self w586492, Complex.log_one, add_zero, Complex.add_re, Complex.log_re, norm_div,
    Real.log_div (norm_ne_zero_iff.2 n) (norm_ne_zero_iff.2 w586492)]
  linarith

theorem w107538 {p : ℕ} {f : (Fin p → ℂ) → ℂ} {z : Fin p → ℂ} (w975834 : AnalyticAt ℂ f z) {V : Matrix (Fin p) (Fin p) ℂ} {b : (Fin p → ℂ) → Fin p → ℂ}
    (h : ∀ j, fderiv ℂ f z (Pi.single j 1) = ∑ i, V j i * b z i) (v : Fin p → ℂ) : AnalyticAt ℂ (fun s : ℂ => f (z + s • v)) 0 ∧
      HasDerivAt (fun s : ℂ => f (z + s • v)) (∑ i, (v ᵥ* V) i * b (z + (0 : ℂ) • v) i) 0 := by
  have l : AnalyticAt ℂ (fun s : ℂ => z + s • v) 0 := by fun_prop
  have w702372 : z + (0 : ℂ) • v = z := by simp
  have l1 : HasDerivAt (fun s : ℂ => z + s • v) v 0 := by simpa using ((hasDerivAt_id (0 : ℂ)).smul_const v).const_add z
  refine ⟨w975834.comp_of_eq l w702372, ?_⟩
  have d := w975834.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 l1 w702372.symm
  have e : fderiv ℂ f z v = ∑ i, (v ᵥ* V) i * b z i := by
    refine (congrArg _ (pi_eq_sum_univ' v)).trans ?_
    simp only [map_sum, map_smul, h, smul_eq_mul, Matrix.vecMul, dotProduct, Finset.mul_sum, Finset.sum_mul, mul_assoc]
    exact Finset.sum_comm
  rw [w702372, ← e]
  exact d

theorem w437290 {X : Type} [TopologicalSpace X] {p : ℕ} {V : X → Matrix (Fin p) (Fin p) ℂ} {y : X} (w246706 : ContinuousAt V y) (d : (V y).det ≠ 0)
    {c : ℝ} (c0 : 0 < c) : ∃ c' > (0 : ℝ), ∀ᶠ z in 𝓝 y, ∀ M : Matrix (Fin p) (Fin p) ℂ, 1 < c' * ‖M.det‖ ^ 2 → (p : ℝ) ≤ ∑ j, c * ‖M j ᵥ* V z‖ ^ 2 := by
  have d0 : 0 < ‖(V y).det‖ := norm_pos_iff.2 d
  have cd : ContinuousAt (fun z => ‖(V z).det‖) y := ((continuous_id.matrix_det).continuousAt.comp w246706).norm
  obtain ⟨K, hK⟩ := (isCompact_closedBall (0 : Fin p → Fin p → ℂ) √(p / c)).exists_bound_of_continuousOn
    (f := fun N => (Matrix.of N).det) (Continuous.matrix_det (A := fun N : Fin p → Fin p → ℂ => Matrix.of N) continuous_id).continuousOn
  have K0 : 0 ≤ K := (norm_nonneg _).trans (hK 0 (mem_closedBall_self (Real.sqrt_nonneg _)))
  refine ⟨(‖(V y).det‖ / 2 / (K + 1)) ^ 2, by positivity, (cd.eventually (eventually_gt_nhds (half_lt_self d0))).mono fun z s2 M hM =>
    not_lt.1 fun n => ?_⟩
  have b := hK (fun j => M j ᵥ* V z) (mem_closedBall_zero_iff.2 ((pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun j =>
    Real.le_sqrt_of_sq_le ((le_div_iff₀' c0).2 ((Finset.single_le_sum (f := fun j => c * ‖M j ᵥ* V z‖ ^ 2)
      (fun _ _ => by positivity) (Finset.mem_univ j)).trans n.le))))
  have b' : ‖(M * V z).det‖ ≤ K := b
  rw [Matrix.det_mul, norm_mul] at b'
  rw [← mul_pow] at hM
  refine hM.not_ge (pow_le_one₀ (by positivity) ?_)
  rw [div_mul_eq_mul_div, div_le_one (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left s2.le (norm_nonneg M.det)]

end w341306.w311204
