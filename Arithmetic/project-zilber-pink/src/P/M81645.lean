module
public import Mathlib

@[expose] public section

open MeasureTheory Filter Topology Complex Asymptotics
noncomputable section
namespace w357961.w737548

theorem w154631 {ι : Type*} (s : Finset ι) {a b : ι → ℂ} (ha : ∀ c, ‖a c‖ ≤ 1)
    (hb : ∀ c, ‖b c‖ ≤ 1) : ‖∏ c ∈ s, a c - ∏ c ∈ s, b c‖ ≤ ∑ c ∈ s, ‖a c - b c‖ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.sum_insert hi]
    have hA : ‖∏ c ∈ s, a c‖ ≤ 1 := by
      rw [norm_prod]; exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun c _ => ha c
    calc ‖a i * ∏ c ∈ s, a c - b i * ∏ c ∈ s, b c‖
        = ‖(a i - b i) * ∏ c ∈ s, a c + b i * (∏ c ∈ s, a c - ∏ c ∈ s, b c)‖ := by congr 1; ring
      _ ≤ ‖a i - b i‖ * 1 + 1 * ∑ c ∈ s, ‖a c - b c‖ := by
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_) <;> rw [norm_mul]
        · exact mul_le_mul_of_nonneg_left hA (norm_nonneg _)
        · exact mul_le_mul (hb i) ih (norm_nonneg _) zero_le_one
      _ = _ := by ring

theorem w038885 (v : ℝ) :
    (fun t : ℝ => cexp (-(v * t ^ 2 / 2)) - (1 - v * t ^ 2 / 2)) =o[𝓝 0] fun t => t ^ 2 := by
  have hg : Tendsto (fun t : ℝ => (-(v * t ^ 2 / 2) : ℂ)) (𝓝 0) (𝓝 0) := by
    have : Continuous (fun t : ℝ => (-(v * t ^ 2 / 2) : ℂ)) := by fun_prop
    simpa using this.tendsto 0
  have hO : (fun t : ℝ => (-(v * t ^ 2 / 2) : ℂ)) =O[𝓝 0] fun t : ℝ => t ^ 2 :=
    .of_bound (|v| / 2) (.of_forall fun t => le_of_eq (by simp [sq_abs]; ring))
  refine (((Complex.exp_sub_sum_range_succ_isLittleO_pow 1).comp_tendsto hg).trans_isBigO
    (by simpa [Function.comp_def] using hO)).congr_left fun t => ?_
  simp [Finset.sum_range_succ]; ring

theorem w717598 (ν : Measure ℝ) [IsProbabilityMeasure ν] (h2 : MemLp id 2 ν)
    (h0 : ∫ x, x ∂ν = 0) :
    (fun t : ℝ => charFun ν t - cexp (-((∫ x, x ^ 2 ∂ν : ℝ) * t ^ 2 / 2))) =o[𝓝 0] fun t => t ^ 2 := by
  have key : ∀ t : ℝ, taylorWithinEval (charFun ν) 2 Set.univ 0 t
      = 1 - (∫ x, x ^ 2 ∂ν : ℝ) * t ^ 2 / 2 := fun t => by
    rw [taylorWithinEval_charFun_zero h2 t]
    simp [Finset.sum_range_succ, h0]
    ring_nf; rw [Complex.I_sq]; ring
  have ht := taylor_isLittleO_univ (x₀ := 0) (contDiff_charFun h2)
  simp_rw [key, sub_zero] at ht
  exact (ht.sub (w038885 _)).congr_left fun t => by ring

theorem w782386 {ι : Type*} {s : ℕ → Finset ι} {w : ℕ → ι → ℝ} (hsq : ∀ i, ∑ c ∈ s i, w i c ^ 2 = 1)
    (hw : ∀ ε > 0, ∀ᶠ i in atTop, ∀ c ∈ s i, |w i c| ≤ ε) {φ : ℝ → ℂ} (hφ : ∀ t, ‖φ t‖ ≤ 1) {v : ℝ} (w573381 : 0 ≤ v)
    (ho : (fun t : ℝ => φ t - cexp (-(v * t ^ 2 / 2))) =o[𝓝 0] fun t => t ^ 2) :
    Tendsto (fun i => ∏ c ∈ s i, φ (w i c)) atTop (𝓝 (cexp (-(v / 2)))) := by
  have he1 : ∀ t : ℝ, ‖cexp (-(v * t ^ 2 / 2))‖ ≤ 1 := fun t => by
    rw [show (-(v * t ^ 2 / 2) : ℂ) = ((-(v * t ^ 2 / 2) : ℝ) : ℂ) by push_cast; ring,
      Complex.norm_exp_ofReal, Real.exp_le_one_iff]
    have := mul_nonneg w573381 (sq_nonneg t); linarith
  have he : ∀ i, ∏ c ∈ s i, cexp (-(v * w i c ^ 2 / 2)) = cexp (-(v / 2)) := fun i => by
    have h1 : (∑ c ∈ s i, (w i c : ℂ) ^ 2) = 1 := by exact_mod_cast hsq i
    rw [← Complex.exp_sum]; congr 1
    rw [show -((v : ℂ) / 2) = -(v / 2) * ∑ c ∈ s i, (w i c : ℂ) ^ 2 by rw [h1, mul_one], Finset.mul_sum]
    exact Finset.sum_congr rfl fun c _ => by ring
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hb⟩ := Metric.eventually_nhds_iff.1 (ho.def (half_pos hε))
  filter_upwards [hw (δ / 2) (half_pos hδ)] with i hi
  rw [dist_eq_norm, ← he i]
  calc _ ≤ ∑ c ∈ s i, ‖φ (w i c) - cexp (-(v * w i c ^ 2 / 2))‖ :=
        w154631 _ (fun c => hφ _) (fun c => he1 _)
    _ ≤ ∑ c ∈ s i, ε / 2 * w i c ^ 2 := Finset.sum_le_sum fun c hc =>
        (hb (by rw [dist_zero_right, Real.norm_eq_abs]; linarith [hi c hc])).trans_eq
          (by rw [norm_pow, Real.norm_eq_abs, sq_abs])
    _ = ε / 2 := by rw [← Finset.mul_sum, hsq, mul_one]
    _ < ε := half_lt_self hε

end w357961.w737548
