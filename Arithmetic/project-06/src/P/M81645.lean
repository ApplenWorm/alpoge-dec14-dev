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
  | insert c s hc ih =>
    have hA : ‖∏ d ∈ s, a d‖ ≤ 1 := by
      rw [norm_prod]
      exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) fun d _ => ha d
    rw [Finset.prod_insert hc, Finset.prod_insert hc, Finset.sum_insert hc]
    calc ‖a c * ∏ d ∈ s, a d - b c * ∏ d ∈ s, b d‖
        = ‖(a c - b c) * ∏ d ∈ s, a d + b c * (∏ d ∈ s, a d - ∏ d ∈ s, b d)‖ := by congr 1; ring
      _ ≤ ‖a c - b c‖ * ‖∏ d ∈ s, a d‖ + ‖b c‖ * ‖∏ d ∈ s, a d - ∏ d ∈ s, b d‖ := by
          simpa only [norm_mul] using norm_add_le ((a c - b c) * ∏ d ∈ s, a d) (b c * (∏ d ∈ s, a d - ∏ d ∈ s, b d))
      _ ≤ ‖a c - b c‖ + ∑ d ∈ s, ‖a d - b d‖ :=
          add_le_add (mul_le_of_le_one_right (norm_nonneg _) hA)
            ((mul_le_of_le_one_left (norm_nonneg _) (hb c)).trans ih)

theorem w038885 (v : ℝ) :
    (fun t : ℝ => cexp (-(v * t ^ 2 / 2)) - (1 - v * t ^ 2 / 2)) =o[𝓝 0] fun t => t ^ 2 := by
  have w354342 : (fun x : ℂ => cexp x - (1 + x)) =o[𝓝 0] fun x => x := by
    simpa [sub_sub] using (Complex.hasDerivAt_exp 0).isLittleO
  have hlim : Tendsto (fun t : ℝ => -((v : ℂ) * t ^ 2 / 2)) (𝓝 0) (𝓝 0) :=
    Continuous.tendsto' (by fun_prop) _ _ (by simp)
  have hO : (fun t : ℝ => -((v : ℂ) * t ^ 2 / 2)) =O[𝓝 0] fun t => t ^ 2 :=
    IsBigO.of_bound |v| (Eventually.of_forall fun t => by
      simp only [norm_neg, norm_div, norm_mul, norm_pow, norm_real, Real.norm_eq_abs, Complex.norm_ofNat]
      have : 0 ≤ |v| * |t| ^ 2 := by positivity
      linarith)
  exact (w354342.comp_tendsto hlim).trans_isBigO hO

theorem w717598 (ν : Measure ℝ) [IsProbabilityMeasure ν] (h2 : MemLp id 2 ν)
    (h0 : ∫ x, x ∂ν = 0) :
    (fun t : ℝ => charFun ν t - cexp (-((∫ x, x ^ 2 ∂ν : ℝ) * t ^ 2 / 2))) =o[𝓝 0] fun t => t ^ 2 := by
  have hT (t : ℝ) : taylorWithinEval (charFun ν) 2 Set.univ 0 t = 1 - (∫ x, x ^ 2 ∂ν : ℝ) * t ^ 2 / 2 := by
    have := taylorWithinEval_charFun_two_zero (P := ν) (X := id) aemeasurable_id (by simpa using h2) t
    simpa [h0] using this
  have w853878 : (fun t : ℝ => charFun ν t - (1 - (∫ x, x ^ 2 ∂ν : ℝ) * t ^ 2 / 2)) =o[𝓝 0] fun t => t ^ 2 := by
    simpa only [hT, sub_zero] using taylor_isLittleO_univ (x₀ := 0) (contDiff_charFun (n := 2) h2)
  exact (w853878.sub (w038885 (∫ x, x ^ 2 ∂ν))).congr_left fun t => by ring

theorem w782386 {ι : Type*} {s : ℕ → Finset ι} {w : ℕ → ι → ℝ} (hsq : ∀ i, ∑ c ∈ s i, w i c ^ 2 = 1)
    (hw : ∀ ε > 0, ∀ᶠ i in atTop, ∀ c ∈ s i, |w i c| ≤ ε) {φ : ℝ → ℂ} (hφ : ∀ t, ‖φ t‖ ≤ 1) {v : ℝ} (w573381 : 0 ≤ v)
    (ho : (fun t : ℝ => φ t - cexp (-(v * t ^ 2 / 2))) =o[𝓝 0] fun t => t ^ 2) :
    Tendsto (fun i => ∏ c ∈ s i, φ (w i c)) atTop (𝓝 (cexp (-(v / 2)))) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨δ, hδ, w740289⟩ := Metric.eventually_nhds_iff.1 (ho.bound (half_pos hε))
  filter_upwards [hw _ (half_pos hδ)] with i hi
  have w685657 : cexp (-(v / 2)) = ∏ c ∈ s i, cexp (-(v * (w i c) ^ 2 / 2)) := by
    have w227713 : ∑ c ∈ s i, (w i c : ℂ) ^ 2 = 1 := by exact_mod_cast hsq i
    rw [← Complex.exp_sum, Finset.sum_neg_distrib, ← Finset.sum_div, ← Finset.mul_sum, w227713, mul_one]
  have hunit (c : ι) : ‖cexp (-(v * (w i c) ^ 2 / 2))‖ ≤ 1 := by
    have : -((v : ℂ) * (w i c) ^ 2 / 2) = ((-(v * w i c ^ 2 / 2) : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.norm_exp_ofReal, Real.exp_le_one_iff, neg_nonpos]
    positivity
  rw [dist_eq_norm, w685657]
  calc _ ≤ ∑ c ∈ s i, ‖φ (w i c) - cexp (-(v * (w i c) ^ 2 / 2))‖ :=
        w154631 _ (fun c => hφ _) hunit
    _ ≤ ∑ c ∈ s i, ε / 2 * w i c ^ 2 := by
        refine Finset.sum_le_sum fun c hc => ?_
        have hc' : dist (w i c) 0 < δ := by
          rw [Real.dist_eq, sub_zero]
          linarith [hi c hc]
        simpa using w740289 hc'
    _ < ε := by
        rw [← Finset.mul_sum, hsq i, mul_one]
        exact half_lt_self hε

end w357961.w737548
