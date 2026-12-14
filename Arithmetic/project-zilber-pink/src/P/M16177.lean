import Mathlib
import P.M33870
import P.M62015


namespace v648205
namespace Core
namespace v463025

open Complex Filter Topology MeasureTheory

private lemma w591202 (x a c σ : ℝ) (hx : 0 < x) (ha : a ≤ σ) (hc : σ ≤ c) :
    x ^ (σ - 1) ≤ x ^ (a - 1) + x ^ (c - 1) := by
  have h1 : 0 ≤ x ^ (a - 1) := Real.rpow_nonneg hx.le _
  have h2 : 0 ≤ x ^ (c - 1) := Real.rpow_nonneg hx.le _
  rcases le_or_gt x 1 with hx1 | hx1
  · have := Real.rpow_le_rpow_of_exponent_ge hx hx1 (show a - 1 ≤ σ - 1 by linarith)
    linarith
  · have := Real.rpow_le_rpow_of_exponent_le hx1.le (show σ - 1 ≤ c - 1 by linarith)
    linarith

private noncomputable def w517958 (n : ℕ) (x : ℝ) : ℝ :=
  Set.indicator (Set.Ioc 0 (n : ℝ)) (fun x : ℝ => (1 - x / n) ^ n) x

private lemma w398256 (n : ℕ) : Measurable (w517958 n) :=
  Measurable.indicator (by fun_prop) measurableSet_Ioc

private lemma w303039 (n : ℕ) (x : ℝ) :
    0 ≤ w517958 n x ∧ w517958 n x ≤ Real.exp (-x) := by
  unfold w517958
  by_cases h : x ∈ Set.Ioc 0 (n : ℝ)
  · rw [Set.indicator_of_mem h]
    have hn : (0 : ℝ) < n := lt_of_lt_of_le h.1 h.2
    refine ⟨pow_nonneg (sub_nonneg.mpr (div_le_one_of_le₀ h.2 hn.le)) _, ?_⟩
    exact Real.one_sub_div_pow_le_exp_neg h.2
  · rw [Set.indicator_of_notMem h]
    exact ⟨le_rfl, (Real.exp_pos _).le⟩

private lemma w621483 (x : ℝ) (hx : 0 < x) :
    Tendsto (fun n : ℕ => w517958 n x) atTop (𝓝 (Real.exp (-x))) := by
  apply Tendsto.congr'
  · change ∀ᶠ n : ℕ in atTop, (1 - x / n) ^ n = w517958 n x
    filter_upwards [eventually_ge_atTop ⌈x⌉₊] with n hn
    rw [Nat.ceil_le] at hn
    unfold w517958
    rw [Set.indicator_of_mem (show x ∈ Set.Ioc 0 (n : ℝ) from ⟨hx, hn⟩)]
  · convert Real.tendsto_one_add_div_pow_exp (-x) using 1
    ext1 n
    rw [neg_div, ← sub_eq_add_neg]

private noncomputable def w075042 (a c : ℝ) (n : ℕ) : ℝ :=
  ∫ x in Set.Ioi (0 : ℝ), |w517958 n x - Real.exp (-x)| * (x ^ (a - 1) + x ^ (c - 1))

private lemma w671530 (a c : ℝ) (ha : 0 < a) (hc : 0 < c) :
    IntegrableOn (fun x : ℝ => Real.exp (-x) * (x ^ (a - 1) + x ^ (c - 1))) (Set.Ioi 0) := by
  have := (Real.GammaIntegral_convergent ha).add (Real.GammaIntegral_convergent hc)
  refine this.congr_fun (fun x _ => ?_) measurableSet_Ioi
  simp only [Pi.add_apply]
  ring

private lemma w321222 (a c : ℝ) (ha : 0 < a) (hc : 0 < c) (n : ℕ) :
    IntegrableOn (fun x : ℝ => |w517958 n x - Real.exp (-x)| * (x ^ (a - 1) + x ^ (c - 1)))
      (Set.Ioi 0) := by
  refine Integrable.mono' (w671530 a c ha hc) ?_ ?_
  · exact ((((w398256 n).sub (by fun_prop)).abs).mul (by fun_prop)).aestronglyMeasurable
  · rw [ae_restrict_iff' measurableSet_Ioi]
    filter_upwards with x hx
    have hx' : (0 : ℝ) < x := hx
    obtain ⟨h0, h1⟩ := w303039 n x
    have hw : 0 ≤ x ^ (a - 1) + x ^ (c - 1) :=
      add_nonneg (Real.rpow_nonneg hx'.le _) (Real.rpow_nonneg hx'.le _)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hw, abs_abs]
    gcongr
    rw [abs_le]
    constructor <;> linarith

private lemma w527933 (a c : ℝ) (ha : 0 < a) (hc : 0 < c) :
    Tendsto (w075042 a c) atTop (𝓝 0) := by
  have key := tendsto_integral_of_dominated_convergence
    (μ := volume.restrict (Set.Ioi (0 : ℝ)))
    (F := fun n x => |w517958 n x - Real.exp (-x)| * (x ^ (a - 1) + x ^ (c - 1)))
    (f := fun _ => (0 : ℝ))
    (fun x => Real.exp (-x) * (x ^ (a - 1) + x ^ (c - 1)))
    (fun n => (w321222 a c ha hc n).1) (w671530 a c ha hc) ?_ ?_
  · show Tendsto (fun n : ℕ => ∫ x in Set.Ioi (0 : ℝ),
        |w517958 n x - Real.exp (-x)| * (x ^ (a - 1) + x ^ (c - 1))) atTop (𝓝 0)
    simpa using key
  · intro n
    rw [ae_restrict_iff' measurableSet_Ioi]
    filter_upwards with x hx
    have hx' : (0 : ℝ) < x := hx
    obtain ⟨h0, h1⟩ := w303039 n x
    have hw : 0 ≤ x ^ (a - 1) + x ^ (c - 1) :=
      add_nonneg (Real.rpow_nonneg hx'.le _) (Real.rpow_nonneg hx'.le _)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hw, abs_abs]
    gcongr
    rw [abs_le]
    constructor <;> linarith
  · rw [ae_restrict_iff' measurableSet_Ioi]
    filter_upwards with x hx
    have hx' : (0 : ℝ) < x := hx
    have h := ((w621483 x hx').sub_const (Real.exp (-x))).abs.mul_const
      (x ^ (a - 1) + x ^ (c - 1))
    simpa using h

private lemma w964025 (s : ℂ) (hs : 0 < s.re) (n : ℕ) (hn : n ≠ 0) :
    GammaSeq s n = ∫ x in Set.Ioi (0 : ℝ), ((w517958 n x : ℝ) : ℂ) * (x : ℂ) ^ (s - 1) := by
  rw [GammaSeq_eq_approx_Gamma_integral hs hn,
    intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ n)]
  have hI := MeasureTheory.integral_indicator (μ := volume.restrict (Set.Ioi (0 : ℝ)))
    (f := fun x : ℝ => ((1 - x / n) ^ n : ℝ) * (x : ℂ) ^ (s - 1))
    (measurableSet_Ioc : MeasurableSet (Set.Ioc (0 : ℝ) n))
  rw [Measure.restrict_restrict_of_subset Set.Ioc_subset_Ioi_self] at hI
  rw [← hI]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  unfold w517958
  by_cases h : x ∈ Set.Ioc 0 (n : ℝ)
  · simp only [Set.indicator_of_mem h]
  · simp [Set.indicator_of_notMem h]

private lemma w924988 (a c : ℝ) (ha : 0 < a) (hc : 0 < c) (s : ℂ)
    (hsa : a ≤ s.re) (w890153 : s.re ≤ c) (n : ℕ) (hn : n ≠ 0) :
    ‖Gamma s - GammaSeq s n‖ ≤ w075042 a c n := by
  have hs : 0 < s.re := lt_of_lt_of_le ha hsa
  have hG : IntegrableOn (fun x : ℝ => ((Real.exp (-x) : ℝ) : ℂ) * (x : ℂ) ^ (s - 1))
      (Set.Ioi 0) := Complex.GammaIntegral_convergent hs
  have hcp : AEStronglyMeasurable (fun x : ℝ => (x : ℂ) ^ (s - 1))
      (volume.restrict (Set.Ioi (0 : ℝ))) :=
    (Complex.measurable_ofReal.pow_const _).aestronglyMeasurable
  have hT : IntegrableOn (fun x : ℝ => ((w517958 n x : ℝ) : ℂ) * (x : ℂ) ^ (s - 1))
      (Set.Ioi 0) := by
    refine Integrable.mono' (Real.GammaIntegral_convergent hs) ?_ ?_
    · exact ((Complex.measurable_ofReal.comp (w398256 n)).aestronglyMeasurable).mul hcp
    · rw [ae_restrict_iff' measurableSet_Ioi]
      filter_upwards with x hx
      have hx' : (0 : ℝ) < x := hx
      obtain ⟨h0, h1⟩ := w303039 n x
      rw [norm_mul, Complex.norm_of_nonneg h0, norm_cpow_eq_rpow_re_of_pos hx', sub_re, one_re]
      gcongr
  rw [Gamma_eq_integral hs, GammaIntegral, w964025 s hs n hn,
    ← integral_sub hG hT]
  refine (norm_integral_le_integral_norm _).trans ?_
  refine integral_mono_of_nonneg (ae_of_all _ fun x => norm_nonneg _)
    (w321222 a c ha hc n) ?_
  rw [EventuallyLE, ae_restrict_iff' measurableSet_Ioi]
  filter_upwards with x hx
  have hx' : (0 : ℝ) < x := hx
  have e : ((Real.exp (-x) : ℝ) : ℂ) * (x : ℂ) ^ (s - 1) - ((w517958 n x : ℝ) : ℂ) *
      (x : ℂ) ^ (s - 1) = ((Real.exp (-x) - w517958 n x : ℝ) : ℂ) * (x : ℂ) ^ (s - 1) := by
    push_cast; ring
  rw [e, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm,
    norm_cpow_eq_rpow_re_of_pos hx', sub_re, one_re]
  gcongr
  exact w591202 x a c s.re hx' hsa w890153

theorem w859552 (a b : ℝ) (ha : 0 < a) :
    TendstoUniformlyOn (fun n : ℕ => fun s : ℂ => GammaSeq s n) Gamma atTop
      {s : ℂ | a ≤ s.re ∧ s.re ≤ b} := by
  have hc : 0 < max a b := lt_of_lt_of_le ha (le_max_left a b)
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hE := (w527933 a (max a b) ha hc).eventually (gt_mem_nhds hε)
  filter_upwards [hE, eventually_ne_atTop 0] with n hn w143865 s hs
  rw [dist_eq_norm]
  exact lt_of_le_of_lt
    (w924988 a (max a b) ha hc s hs.1 (hs.2.trans (le_max_right a b)) n w143865) hn

end v463025
end Core
end v648205
