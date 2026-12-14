module

public import Mathlib.Topology.EMetricSpace.BoundedVariation
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.EMetricSpace.VariationOnFromTo

@[expose] public section

namespace w920300.w729289

theorem w706139 {T h : ℝ} (hh : 0 < h) (w646872 : h ≤ T) {F : ℝ → ℝ}
    (hm : Measurable F) (hbv : BoundedVariationOn F (Set.Icc 0 T)) :
    ∫ v in h..T, |F v - F (v - h)| ≤ h * (eVariationOn F (Set.Icc 0 T)).toReal := by
  set s := Set.Icc (0 : ℝ) T with hs
  have hT : 0 ≤ T := hh.le.trans w646872
  have hl : LocallyBoundedVariationOn F s := hbv.locallyBoundedVariationOn
  have h0 : (0 : ℝ) ∈ s := ⟨le_rfl, hT⟩
  have w136683 : h ∈ s := ⟨hh.le, w646872⟩
  have hTs : T ∈ s := ⟨hT, le_rfl⟩
  have w112154 : T - h ∈ s := ⟨by linarith, by linarith⟩
  set V : ℝ → ℝ := variationOnFromTo F s 0 with hV
  have w281939 : MonotoneOn V s := variationOnFromTo.monotoneOn hl h0
  have w450776 : ∀ a b, a ∈ s → b ∈ s → IntervalIntegrable V MeasureTheory.volume a b :=
    fun a b ha hb => (w281939.mono (Set.uIcc_subset_Icc ha hb)).intervalIntegrable
  have w539165 : IntervalIntegrable (fun v => V (v - h)) MeasureTheory.volume h T := by
    apply MonotoneOn.intervalIntegrable
    intro x hx y hy hxy
    rw [Set.uIcc_of_le w646872] at hx hy
    exact w281939 ⟨by linarith [hx.1], by linarith [hx.2]⟩ ⟨by linarith [hy.1], by linarith [hy.2]⟩
      (by linarith)
  have w167635 : ∀ v ∈ Set.Icc h T, |F v - F (v - h)| ≤ V v - V (v - h) := fun v w573381 =>
    variationOnFromTo.abs_sub_le_sub_of_le hl h0 ⟨by linarith [w573381.1], by linarith [w573381.2]⟩
      ⟨by linarith [w573381.1], w573381.2⟩ (by linarith)
  have hD : IntervalIntegrable (fun v => V v - V (v - h)) MeasureTheory.volume h T :=
    (w450776 h T w136683 hTs).sub w539165
  have w321595 : IntervalIntegrable (fun v => |F v - F (v - h)|) MeasureTheory.volume h T := by
    refine hD.mono_fun (by fun_prop : Measurable fun v => |F v - F (v - h)|).aestronglyMeasurable ?_
    rw [Set.uIoc_of_le w646872]
    refine (MeasureTheory.ae_restrict_iff' measurableSet_Ioc).mpr
      (Filter.Eventually.of_forall fun v w573381 => ?_)
    simp only [Real.norm_eq_abs, abs_abs]
    exact (w167635 v ⟨w573381.1.le, w573381.2⟩).trans (le_abs_self _)
  have hshift : ∫ v in h..T, V (v - h) = ∫ v in (0 : ℝ)..(T - h), V v := by
    have e := intervalIntegral.integral_comp_sub_right (f := V) (a := h) (b := T) h
    simpa only [sub_self] using e
  have e1 := intervalIntegral.integral_add_adjacent_intervals (w450776 0 h h0 w136683) (w450776 h T w136683 hTs)
  have e2 := intervalIntegral.integral_add_adjacent_intervals (w450776 0 (T - h) h0 w112154)
    (w450776 (T - h) T w112154 hTs)
  have w974735 : ∫ v in (T - h)..T, V v ≤ h * V T := by
    have hc := intervalIntegral.integral_mono_on (by linarith) (w450776 (T - h) T w112154 hTs)
      (intervalIntegrable_const (c := V T)) (fun x hx => w281939 ⟨by linarith [hx.1], hx.2⟩ hTs hx.2)
    simpa using hc
  have w800715 : 0 ≤ ∫ v in (0 : ℝ)..h, V v :=
    intervalIntegral.integral_nonneg hh.le (fun x hx => variationOnFromTo.nonneg_of_le F s hx.1)
  have w778637 : V T = (eVariationOn F s).toReal := by
    rw [hV, variationOnFromTo.eq_of_le F s hT, hs, Set.inter_self]
  have w137697 := intervalIntegral.integral_mono_on w646872 w321595 hD w167635
  rw [intervalIntegral.integral_sub (w450776 h T w136683 hTs) w539165, hshift] at w137697
  rw [← w778637]
  linarith

end w920300.w729289
