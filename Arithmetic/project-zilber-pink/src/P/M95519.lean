module

public import P.M65838

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
namespace w560912
open w903466
variable {L : Type*} [w694147 L]

private def v036057 (s a : ℝ) : ℝ := (if a ≤ s then 1 else 0) - if a ≤ 0 then 1 else 0

private theorem w705388 (s a : ℝ) :
    v036057 s a = (Ioc 0 s).indicator 1 a - (Ioc s 0).indicator 1 a ∧
    |v036057 s a| = (Ioc 0 s).indicator 1 a + (Ioc s 0).indicator 1 a := by
  simp only [v036057, indicator_apply, mem_Ioc, Pi.one_apply]
  by_cases h₁ : a ≤ s <;> by_cases h₂ : a ≤ 0 <;> by_cases h₃ : s < a <;>
    simp [h₁, h₂, h₃] <;> linarith

private theorem w146848 (a b : ℝ) : Integrable ((Ioc a b).indicator (1 : ℝ → ℝ)) :=
  (integrableOn_const (C := (1 : ℝ)) measure_Ioc_lt_top.ne).integrable_indicator measurableSet_Ioc

private theorem w314542 (s : ℝ) : ∫ a, v036057 s a = s ∧ ∫ a, |v036057 s a| = |s| := by
  simp only [↓(w705388 _ _).2, (w705388 _ _).1,
    integral_sub (w146848 0 s) (w146848 s 0),
    integral_add (w146848 0 s) (w146848 s 0),
    integral_indicator_one measurableSet_Ioc, Real.volume_real_Ioc, sub_zero, zero_sub,
    max_zero_sub_max_neg_zero_eq_self, max_zero_add_max_neg_zero_eq_abs_self, and_self]

private theorem w277475 (x y : w560912 L) :
    Integrable (fun q : (ℝ × ℝ) × ℝ => v036057 q.1.1 q.2 * q.1.2) ((w663959 x y).prod volume) := by
  refine (integrable_prod_iff ?_).2 ⟨.of_forall fun p => ?_, ?_⟩
  · refine (Measurable.sub ?_ ?_).mul measurable_fst.snd |>.aestronglyMeasurable <;>
      exact Measurable.ite (measurableSet_le measurable_snd (by fun_prop)) measurable_const
        measurable_const
  · exact (((w146848 0 p.1).sub (w146848 p.1 0)).congr
      (.of_forall fun a => (w705388 _ a).1.symm)).mul_const p.2
  refine (w074202 x y).norm.congr (.of_forall fun p => ?_)
  simp only [norm_mul, Real.norm_eq_abs, integral_mul_const, (w314542 _).2]

private theorem w371685 (x y : w560912 L) (a : ℝ) :
    w530770 (v777704 (x.step a)) y - (if a ≤ 0 then y.v463997 else 0) = ∫ p, v036057 p.1 a * p.2 ∂w663959 x y := by
  have hi : Integrable (fun p : ℝ × ℝ => if a ≤ p.1 then p.2 else 0) (w663959 x y) :=
    (w495244 x y).mono
      (Measurable.ite (measurableSet_le measurable_const measurable_fst) measurable_snd
        measurable_const).aestronglyMeasurable (.of_forall fun p => by split_ifs <;> simp)
  rw [w315221]
  split_ifs with h
  on_goal 1 => rw [w734201 x y, ← integral_sub hi (w495244 x y)]
  on_goal 2 => rw [sub_zero]
  all_goals exact integral_congr_ae (.of_forall fun p => by
    simp only [v036057, h, ↓reduceIte]; split_ifs <;> ring)

theorem w527455 (x y : w560912 L) :
    Integrable fun a => w530770 (v777704 (x.step a)) y - if a ≤ 0 then y.v463997 else 0 :=
  (w277475 x y).integral_prod_right.congr (.of_forall fun a => (w371685 x y a).symm)

theorem w447700 (x y : w560912 L) :
    w530770 x y = ∫ a, (w530770 (v777704 (x.step a)) y - if a ≤ 0 then y.v463997 else 0) := by
  simp only [w371685, w360990 x y]
  rw [← integral_integral_swap (w277475 x y)]
  simp only [integral_mul_const, (w314542 _).1]

theorem w164374 (S : L) (x : w560912 L) :
    Integrable fun a => val (S ⊓ x.step a) - if a ≤ 0 then val S else 0 := by
  simpa only [w229852, w489059, inf_comm] using w527455 x (v777704 S)

theorem w881173 (S : L) (x : w560912 L) :
    w530770 (v777704 S) x = ∫ a, (val (S ⊓ x.step a) - if a ≤ 0 then val S else 0) := by
  rw [w903466.w044525, w447700]
  simp only [w229852, w489059, inf_comm]

theorem w403311 (S T : L) : dist (v777704 S) (v777704 T) ^ 2 = w919496.v560712 S T := by
  rw [w903466.v758105, w626534, w626534, w229852, w919496.w080976]

theorem w945007 (x : w560912 L) (a : ℝ) :
    Tendsto (fun b => val (x.step b)) (𝓝[<] a) (𝓝 (val (x.step a))) := by
  have : Nonempty {b // b < a} := ⟨⟨a - 1, by simp⟩⟩
  have w700060 := w694147.w213685 (x.anti.comp_monotone (Subtype.mono_coe (· < a))).directed_ge
  have e : x.step a = ⨅ b : {b // b < a}, x.step b := by rw [x.left a, iInf_subtype']; rfl
  simp only [Function.comp_apply, ← e] at w700060
  refine tendsto_order.2 ⟨fun c hc => eventually_nhdsWithin_of_forall fun b (hb : b < a) =>
    hc.trans_le (w919496.w472769 (x.anti hb.le)), fun c hc => ?_⟩
  obtain ⟨_, ⟨b₀, rfl⟩, -, hb₀⟩ := w700060.exists_between hc
  filter_upwards [Ioo_mem_nhdsLT b₀.2] with b hb
  exact (w919496.w472769 (x.anti hb.1.le)).trans_lt hb₀

theorem w646039 (x : w560912 L) (a : ℝ) :
    Tendsto (fun b => v777704 (x.step b)) (𝓝[<] a) (𝓝 (v777704 (x.step a))) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have h : Tendsto (fun b => √(val (x.step b) - val (x.step a))) (𝓝[<] a) (𝓝 0) := by
    simpa using ((w945007 x a).sub_const (val (x.step a))).sqrt
  refine h.congr' (eventually_nhdsWithin_of_forall fun b (hb : b < a) => ?_)
  rw [← w919496.w217093 (x.anti hb.le), w919496.w640794, ← w403311, Real.sqrt_sq dist_nonneg]

private theorem w757563 {f : ℝ → ℝ} (ae : f =ᵐ[volume] 0) {a : ℝ}
    (cont : Tendsto f (𝓝[<] a) (𝓝 (f a))) : f a = 0 := by
  by_contra h
  obtain ⟨b₀, hb₀, hsub⟩ := mem_nhdsLT_iff_exists_Ioo_subset.1 (cont.eventually_ne h)
  have null : volume (Ioo b₀ a) = 0 := measure_mono_null (fun b hb => hsub hb) (ae_iff.1 ae)
  rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero, sub_nonpos] at null
  exact not_lt.2 null hb₀

theorem w801736 {V y z : w560912 L} (h : w530770 V (y ⊞₂ z) = w530770 V y + w530770 V z) (a : ℝ) :
    w530770 (v777704 (V.step a)) (y ⊞₂ z) = w530770 (v777704 (V.step a)) y + w530770 (v777704 (V.step a)) z := by
  have hy := w527455 V y
  have hz := w527455 V z
  have hyz := w527455 V (y ⊞₂ z)
  have e (b : ℝ) : (w530770 (v777704 (V.step b)) (y ⊞₂ z) - if b ≤ 0 then (y ⊞₂ z).v463997 else 0) -
      ((w530770 (v777704 (V.step b)) y - if b ≤ 0 then y.v463997 else 0) +
        (w530770 (v777704 (V.step b)) z - if b ≤ 0 then z.v463997 else 0)) =
      w530770 (v777704 (V.step b)) (y ⊞₂ z) - (w530770 (v777704 (V.step b)) y + w530770 (v777704 (V.step b)) z) := by
    simp only [w115079]; split_ifs <;> ring
  refine sub_eq_zero.1 (w757563 ((integral_eq_zero_iff_of_nonneg
    (fun b => sub_nonneg.2 (w903466.w828581 _ y z))
    ((hyz.sub (hy.add hz)).congr (.of_forall e))).1 ?_) ?_)
  · exact (integral_congr_ae (.of_forall e)).symm.trans <| (integral_sub hyz (hy.add hz)).trans (by
      rw [integral_add' hy hz, ← w447700, ← w447700, ← w447700, h, sub_self])
  have w454976 (w : w560912 L) :
      Tendsto (fun b => w530770 (v777704 (V.step b)) w) (𝓝[<] a) (𝓝 (w530770 (v777704 (V.step a)) w)) := by
    simp only [w903466.w044525 _ w]
    refine tendsto_iff_dist_tendsto_zero.2 (squeeze_zero (fun b => dist_nonneg)
      (fun b => (Real.dist_eq _ _).trans_le (w903466.w366186 w _ _)) ?_)
    simpa using (tendsto_iff_dist_tendsto_zero.1 (w646039 V a)).const_mul (w225675 w)
  exact (w454976 _).sub ((w454976 y).add (w454976 z))

end w560912
end w357961
