module
public import P.M12837
public import P.M52070

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w883580.Cone.w307353
open w357961 w357961.w080701 w357961.w560388 w903466 v767560 w904492

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {A C : ℕ → ℝ → ℝ≥0} {ι : Type} [Fintype ι]

theorem w043024 (hW : w356041) (hA : w849085 n A) (hC : w849085 n C)
    (hAC : ∀ m, ∀ μ ∈ v383305 p, C m μ ≤ A m μ ∧ A (m + 1) μ ≤ C m μ) {J : Type} [Fintype J]
    {ρ : J → ℕ → ℝ → ℝ≥0} {δ' : ℝ} (w472162 : 0 ≤ δ') {U : ι → Set ℝ} (hU : w584984 p δ' (w459643 p n A C ρ) U)
    {m : ℕ} (hm : m < n) {g : ℝ → ℝ≥0} (hg : Measurable g) {B : ℝ≥0} (hB : ∀ μ, g μ ≤ B) :
    w025060 p (w883580.v036057 p g) (w883580.v036057 p (A m - C m)) ≤
      ∑ i, (w781501 n U A C m i : ℝ) * w025060 p (w883580.v036057 p g) (w868153 (U i)) +
        δ' * (B * p * (w099946 p).real Set.univ) := by
  classical
  have : IsFiniteMeasure (w099946 p) := w357961.w560388.w478601.w059650
  obtain ⟨w262958, w563258, hUc, -, w624315⟩ := hU
  have w743437 : v383305 p = Set.Ioo 1 (p : ℝ) := hW.1 p
  have w196553 : MeasurableSet (v383305 p) := by rw [w743437]; exact measurableSet_Ioo
  have hUI : ∀ i, U i ⊆ v383305 p := fun i => (Set.subset_iUnion U i).trans hUc.le
  obtain ⟨w418024, hBA⟩ := hA.2.1
  have w469651 : ∀ (γ : ℝ → ℝ≥0) μ, w883580.v036057 p γ μ ≤ γ μ := by
    intro γ μ
    unfold w883580.v036057
    by_cases h : μ ∈ v383305 p
    · rw [Set.indicator_of_mem h]
    · rw [Set.indicator_of_notMem h]
      exact zero_le
  have w152636 : ∀ i μ, (w868153 (U i) μ : ℝ) ≤ p := by
    intro i μ
    unfold w868153
    by_cases h : μ ∈ U i
    · rw [Set.indicator_of_mem h]
      have h' := hUI i h
      rw [w743437] at h'
      rw [Real.coe_toNNReal _ (by linarith [h'.1])]
      exact h'.2.le
    · rw [Set.indicator_of_notMem h]
      simp
  have w894435 : Measurable fun μ => (w883580.v036057 p g μ : ℝ) := (hg.indicator w196553).coe_nnreal_real
  have w823475 : Measurable fun μ => (w883580.v036057 p (A m - C m) μ : ℝ) :=
    ((show Measurable (A m - C m) from (hA.1 m).sub (hC.1 m)).indicator w196553).coe_nnreal_real
  have mU : ∀ i, Measurable fun μ => (w868153 (U i) μ : ℝ) := fun i =>
    (measurable_real_toNNReal.indicator (w262958 i)).coe_nnreal_real
  have iL : Integrable (fun μ => (w883580.v036057 p g μ : ℝ) * (w883580.v036057 p (A m - C m) μ : ℝ)) (w099946 p) := by
    refine (integrable_const ((B : ℝ) * w418024)).mono' (w894435.mul w823475).aestronglyMeasurable
      (ae_of_all _ fun μ => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have h1 : (w883580.v036057 p g μ : ℝ) ≤ B := by exact_mod_cast (w469651 g μ).trans (hB μ)
    have h2 : (w883580.v036057 p (A m - C m) μ : ℝ) ≤ w418024 := by
      exact_mod_cast (w469651 _ μ).trans (tsub_le_self.trans (hBA m μ))
    exact mul_le_mul h1 h2 (by positivity) (by positivity)
  have iU : ∀ i, Integrable (fun μ => (w883580.v036057 p g μ : ℝ) * (w868153 (U i) μ : ℝ)) (w099946 p) := by
    intro i
    refine (integrable_const ((B : ℝ) * p)).mono' (w894435.mul (mU i)).aestronglyMeasurable
      (ae_of_all _ fun μ => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have h1 : (w883580.v036057 p g μ : ℝ) ≤ B := by exact_mod_cast (w469651 g μ).trans (hB μ)
    exact mul_le_mul h1 (w152636 i μ) (by positivity) (by positivity)
  have key : ∀ μ, (w883580.v036057 p g μ : ℝ) * (w883580.v036057 p (A m - C m) μ : ℝ) ≤
      ∑ i, (w781501 n U A C m i : ℝ) * ((w883580.v036057 p g μ : ℝ) * (w868153 (U i) μ : ℝ)) + δ' * (B * p) := by
    intro μ
    by_cases hμ : μ ∈ v383305 p
    · obtain ⟨i, hi⟩ : ∃ i, μ ∈ U i := Set.mem_iUnion.1 (hUc ▸ hμ)
      have hμ' := hμ
      rw [w743437] at hμ'
      have hμ0 : 0 < μ := by linarith [hμ'.1]
      have hsum : ∑ j, (w781501 n U A C m j : ℝ) * ((w883580.v036057 p g μ : ℝ) * (w868153 (U j) μ : ℝ)) =
          (w781501 n U A C m i : ℝ) * ((g μ : ℝ) * μ) := by
        rw [Finset.sum_eq_single i]
        · simp only [w883580.v036057, Set.indicator_of_mem hμ, w868153, Set.indicator_of_mem hi,
            Real.coe_toNNReal _ hμ0.le]
        · intro j _ hj
          have hj' : μ ∉ U j := fun h => Set.disjoint_left.1 (w563258 hj) h hi
          simp only [w868153, Set.indicator_of_notMem hj', NNReal.coe_zero, mul_zero]
        · intro h
          exact absurd (Finset.mem_univ i) h
      rw [hsum]
      have hCA := (hAC m μ hμ).1
      have hL : (w883580.v036057 p g μ : ℝ) * (w883580.v036057 p (A m - C m) μ : ℝ) =
          (g μ : ℝ) * ((A m μ : ℝ) - C m μ) := by
        simp only [w883580.v036057, Set.indicator_of_mem hμ, Pi.sub_apply, NNReal.coe_sub hCA]
      rw [hL]
      have hw : ((A m μ : ℝ) - C m μ) / μ - δ' ≤ (w781501 n U A C m i : ℝ) := by
        have : Nonempty (U i) := ⟨⟨μ, hi⟩⟩
        simp only [w781501, if_pos hm, NNReal.coe_iInf]
        refine le_ciInf fun x => ?_
        obtain ⟨x, hx⟩ := x
        have hxI := hUI i hx
        have hx' := hxI
        rw [w743437] at hx'
        have hx0 : 0 < x := by linarith [hx'.1]
        have w635944 := (hAC m x hxI).1
        have ho := w624315 (Sum.inl ⟨m, hm⟩) i μ hi x hx
        simp only [w459643, Sum.elim_inl, Set.indicator_of_mem hμ,
          Set.indicator_of_mem hxI] at ho
        rw [NNReal.coe_div, NNReal.coe_sub w635944, Real.coe_toNNReal _ hx0.le]
        linarith [(abs_le.1 ho).2]
      have hgB : (g μ : ℝ) ≤ B := by exact_mod_cast hB μ
      have hg0 : (0 : ℝ) ≤ g μ := (g μ).2
      have hdiff : (A m μ : ℝ) - C m μ ≤ ((w781501 n U A C m i : ℝ) + δ') * μ :=
        (div_le_iff₀ hμ0).1 (by linarith)
      have hgp : (g μ : ℝ) * μ ≤ B * p := mul_le_mul hgB hμ'.2.le hμ0.le (by positivity)
      have hδ2 := mul_le_mul_of_nonneg_left hgp w472162
      calc (g μ : ℝ) * ((A m μ : ℝ) - C m μ)
          ≤ (g μ : ℝ) * (((w781501 n U A C m i : ℝ) + δ') * μ) :=
            mul_le_mul_of_nonneg_left hdiff hg0
        _ = (w781501 n U A C m i : ℝ) * ((g μ : ℝ) * μ) + δ' * ((g μ : ℝ) * μ) := by ring
        _ ≤ (w781501 n U A C m i : ℝ) * ((g μ : ℝ) * μ) + δ' * (B * p) := by linarith
    · have h0 : w883580.v036057 p g μ = 0 := by simp only [w883580.v036057, Set.indicator_of_notMem hμ]
      simp only [h0, NNReal.coe_zero, zero_mul,  mul_zero, Finset.sum_const_zero, zero_add]
      exact mul_nonneg w472162 (by positivity)
  have w609057 : Integrable (fun μ => ∑ i, (w781501 n U A C m i : ℝ) *
      ((w883580.v036057 p g μ : ℝ) * (w868153 (U i) μ : ℝ))) (w099946 p) :=
    integrable_finsetSum _ fun i _ => (iU i).const_mul _
  unfold w025060
  calc ∫ μ, (w883580.v036057 p g μ : ℝ) * (w883580.v036057 p (A m - C m) μ : ℝ) ∂w099946 p
      ≤ ∫ μ, (∑ i, (w781501 n U A C m i : ℝ) * ((w883580.v036057 p g μ : ℝ) * (w868153 (U i) μ : ℝ)) +
          δ' * (B * p)) ∂w099946 p := integral_mono iL (w609057.add (integrable_const _)) key
    _ = _ := by
        rw [integral_add w609057 (integrable_const _), integral_finsetSum _ fun i _ => (iU i).const_mul _,
          integral_const]
        simp only [integral_const_mul, smul_eq_mul]
        ring

end w883580.Cone.w307353
