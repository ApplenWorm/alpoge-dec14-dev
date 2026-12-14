import P.M86068

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace w439130.w705092.v776857.w887204
open w772194 (v506607 w142498)

theorem w268299 (w : ℂ →₀ ℝ) (δ c : ℝ) {T : Set ℂ} (hT : T.Finite)
    (h : ∀ z ∉ T, (w.sum fun β r => r * Real.log (‖z - β‖ ^ 2)) + δ * Real.log (1 + ‖z‖ ^ 2) ≤ c) (b : ℂ) :
    0 ≤ w b := by
  by_contra hb
  have hb : w b < 0 := not_le.1 hb
  have hmem : b ∈ w.support := Finsupp.mem_support_iff.2 hb.ne
  have w463900 : Tendsto (fun z => Real.log (‖z - b‖ ^ 2)) (𝓝[≠] b) atBot := by
    refine Real.tendsto_log_nhdsNE_zero.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
    · have : ContinuousAt (fun z : ℂ => ‖z - b‖ ^ 2) b := by fun_prop
      simpa using this.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with z hz
      exact pow_ne_zero _ (norm_ne_zero_iff.2 (sub_ne_zero.2 hz))
  have w220781 : ContinuousAt (fun z => ∑ β ∈ w.support.erase b, w β * Real.log (‖z - β‖ ^ 2) +
      δ * Real.log (1 + ‖z‖ ^ 2)) b := by
    refine ContinuousAt.add (tendsto_finsetSum _ fun β hβ => ?_) ?_
    · refine ContinuousAt.mul continuousAt_const (ContinuousAt.log (by fun_prop) ?_)
      exact pow_ne_zero _ (norm_ne_zero_iff.2 (sub_ne_zero.2 (Finset.ne_of_mem_erase hβ).symm))
    · exact ContinuousAt.mul continuousAt_const (ContinuousAt.log (by fun_prop) (by positivity))
  have htop := (w463900.const_mul_atBot_of_neg hb).atTop_add (w220781.tendsto.mono_left nhdsWithin_le_nhds)
  obtain ⟨z, hz, w650175⟩ := ((htop.eventually_gt_atTop c).and
    (hT.eventually_cofinite_notMem.filter_mono (nhdsNE_le_cofinite b))).exists
  have := h z w650175
  rw [Finsupp.sum, ← Finset.add_sum_erase _ _ hmem] at this
  linarith

private theorem w740656 (β : ℂ) :
    Tendsto (fun z : ℂ => Real.log (‖z - β‖ ^ 2) - Real.log (‖z‖ ^ 2)) (Bornology.cobounded ℂ) (𝓝 0) := by
  have hc : ContinuousAt (fun t : ℂ => Real.log (‖1 - β * t‖ ^ 2)) 0 := ContinuousAt.log (by fun_prop) (by simp)
  have h := hc.tendsto.comp (tendsto_inv₀_cobounded (α := ℂ))
  simp only [mul_zero, sub_zero, norm_one, one_pow, Real.log_one] at h
  refine h.congr' ?_
  filter_upwards [Bornology.eventually_ne_cobounded 0, Bornology.eventually_ne_cobounded β] with z h₀ hβ
  rw [← Real.log_div (pow_ne_zero _ (norm_ne_zero_iff.2 (sub_ne_zero.2 hβ))) (pow_ne_zero _ (norm_ne_zero_iff.2 h₀)),
    ← div_pow, ← norm_div, sub_div, div_self h₀, div_eq_mul_inv]
  rfl

private theorem w009537 :
    Tendsto (fun z : ℂ => Real.log (1 + ‖z‖ ^ 2) - Real.log (‖z‖ ^ 2)) (Bornology.cobounded ℂ) (𝓝 0) := by
  have hc : ContinuousAt (fun t : ℂ => Real.log (‖t‖ ^ 2 + 1)) 0 := ContinuousAt.log (by fun_prop) (by simp)
  have h := hc.tendsto.comp (tendsto_inv₀_cobounded (α := ℂ))
  simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add, Real.log_one] at h
  refine h.congr' ?_
  filter_upwards [Bornology.eventually_ne_cobounded 0] with z h₀
  have hn : ‖z‖ ^ 2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.2 h₀)
  rw [← Real.log_div (by positivity) hn, add_div, div_self hn, one_div, ← inv_pow, ← norm_inv]
  rfl

theorem w153692 (w : ℂ →₀ ℝ) (δ c : ℝ) {T : Set ℂ} (hT : T.Finite)
    (h : ∀ z ∉ T, (w.sum fun β r => r * Real.log (‖z - β‖ ^ 2)) + δ * Real.log (1 + ‖z‖ ^ 2) ≤ c) :
    δ + (w.sum fun _ r => r) ≤ 0 := by
  by_contra hs
  have hs : 0 < δ + w.sum fun _ r => r := not_le.1 hs
  have w463900 : Tendsto (fun z : ℂ => Real.log (‖z‖ ^ 2)) (Bornology.cobounded ℂ) atTop :=
    Real.tendsto_log_atTop.comp ((tendsto_pow_atTop two_ne_zero).comp tendsto_norm_cobounded_atTop)
  have w220781 := (tendsto_finsetSum w.support fun β _ => (w740656 β).const_mul (w β)).add
    (w009537.const_mul δ)
  have htop := (w463900.const_mul_atTop hs).atTop_add w220781
  obtain ⟨z, hz, w650175⟩ := ((htop.eventually_gt_atTop c).and
    (hT.eventually_cofinite_notMem.filter_mono (Bornology.le_cofinite ℂ))).exists
  have := h z w650175
  simp only [Finsupp.sum, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul] at this hz
  linarith

theorem w224988 (w : ℂ →₀ ℝ) (δ c : ℝ) {T : Set ℂ} (hT : T.Finite)
    (h : ∀ z ∉ T, (w.sum fun β r => r * Real.log (‖z - β‖ ^ 2)) + δ * Real.log (1 + ‖z‖ ^ 2) ≤ c) : δ ≤ 0 := by
  have h₁ := w153692 w δ c hT h
  have h₂ : 0 ≤ w.sum fun _ r => r := Finset.sum_nonneg fun β _ => w268299 w δ c hT h β
  linarith

end w439130.w705092.v776857.w887204
