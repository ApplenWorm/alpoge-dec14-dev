module
public import P.M12837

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

theorem w770959 (hW : w356041) (hA : w849085 n A) (hC : w849085 n C)
    (hAC : ∀ m, ∀ μ ∈ v383305 p, C m μ ≤ A m μ ∧ A (m + 1) μ ≤ C m μ) {w418024 : ℝ≥0} (hBA : ∀ m μ, A m μ ≤ w418024)
    {J : Type} [Fintype J] {ρ : J → ℕ → ℝ → ℝ≥0}
    (hρ : ∀ j m, Measurable (ρ j m) ∧ ∀ μ ∈ v383305 p, (ρ j m μ : ℝ) ≤ μ) {δ' : ℝ} (w472162 : 0 ≤ δ') {U : ι → Set ℝ}
    (hU : w584984 p δ' (w459643 p n A C ρ) U) {m : ℕ} (hm : m < n) (j : J) {ε : ℝ} (hε0 : 0 ≤ ε)
    (w316566 : ε ≤ 1) :
    (1 - 4 * n * ε) * w025060 p (w883580.v036057 p (ρ j m)) (w883580.v036057 p (A m - C m)) ≤
      ∑ i, (w781501 n U A C m i : ℝ) * (((⨅ μ : U i, ρ j m μ : ℝ≥0) : ℝ) * w254600 p (w868153 (U i)) *
          (1 - (2 * n + 2) * ε - (2 * n + 3) * δ')) +
        δ' * (((1 + 4 * n) * (p ^ 2 + w418024 * p) + (2 * n + 3) * w418024 * p ^ 2) * (w099946 p).real Set.univ) := by
  classical
  obtain ⟨w262958, w563258, hUc, -, w624315⟩ := hU
  have w743437 : v383305 p = Set.Ioo 1 (p : ℝ) := hW.1 p
  have w196553 : MeasurableSet (v383305 p) := by rw [w743437]; exact measurableSet_Ioo
  have hUI : ∀ i, U i ⊆ v383305 p := fun i => (Set.subset_iUnion U i).trans hUc.le
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  have w465735 : (0 : ℝ) ≤ w418024 := w418024.2
  set w : ι → ℝ := fun i => (w781501 n U A C m i : ℝ) with hw
  set r : ι → ℝ := fun i => ((⨅ μ : U i, ρ j m μ : ℝ≥0) : ℝ) with hr
  set s : ℝ → ℝ := fun μ => ∑ i, w i * (r i * (w868153 (U i) μ : ℝ)) with hs
  set f : ℝ → ℝ := fun μ => (w883580.v036057 p (ρ j m) μ : ℝ) * (w883580.v036057 p (A m - C m) μ : ℝ) with hf
  have hw0 : ∀ i, 0 ≤ w i := fun i => NNReal.coe_nonneg _
  have hr0 : ∀ i, 0 ≤ r i := fun i => NNReal.coe_nonneg _
  have w167635 : ∀ μ, 0 ≤ s μ ∧ s μ ≤ f μ ∧ f μ ≤ s μ + δ' * (p ^ 2 + w418024) ∧ f μ ≤ w418024 * p := by
    intro μ
    by_cases hμ : μ ∈ v383305 p
    · obtain ⟨i, hi⟩ : ∃ i, μ ∈ U i := Set.mem_iUnion.1 (hUc ▸ hμ)
      have hμ' := hμ
      rw [w743437] at hμ'
      have hμ0 : 0 < μ := by linarith [hμ'.1]
      have hsμ : s μ = w i * (r i * μ) := by
        simp only [hs]
        rw [Finset.sum_eq_single i]
        · simp only [w868153, Set.indicator_of_mem hi, Real.coe_toNNReal _ hμ0.le]
        · intro k _ hk
          have hk' : μ ∉ U k := fun h => Set.disjoint_left.1 (w563258 hk) h hi
          simp only [w868153, Set.indicator_of_notMem hk', NNReal.coe_zero, mul_zero]
        · intro h
          exact absurd (Finset.mem_univ i) h
      have hCA := (hAC m μ hμ).1
      have hfμ : f μ = (ρ j m μ : ℝ) * ((A m μ : ℝ) - C m μ) := by
        simp only [hf, w883580.v036057, Set.indicator_of_mem hμ, Pi.sub_apply, NNReal.coe_sub hCA]
      have hw1 : w i * μ ≤ (A m μ : ℝ) - C m μ := by
        have h1 : w781501 n U A C m i ≤ (A m μ - C m μ) / μ.toNNReal := by
          simp only [w781501, hm, ↓reduceIte]
          exact ciInf_le (OrderBot.bddBelow _) (⟨μ, hi⟩ : U i)
        have h2 : w i ≤ ((A m μ : ℝ) - C m μ) / μ := by
          have h3 := NNReal.coe_le_coe.2 h1
          rwa [NNReal.coe_div, NNReal.coe_sub hCA, Real.coe_toNNReal _ hμ0.le] at h3
        exact (le_div_iff₀ hμ0).1 h2
      have w503105 : (A m μ : ℝ) - C m μ ≤ (w i + δ') * μ := by
        have : ((A m μ : ℝ) - C m μ) / μ - δ' ≤ w i := by
          have : Nonempty (U i) := ⟨⟨μ, hi⟩⟩
          simp only [hw, w781501, hm, ↓reduceIte, NNReal.coe_iInf]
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
        exact (div_le_iff₀ hμ0).1 (by linarith)
      have hr1 : r i ≤ ρ j m μ := NNReal.coe_le_coe.2 (ciInf_le (OrderBot.bddBelow _) (⟨μ, hi⟩ : U i))
      have w367731 : (ρ j m μ : ℝ) ≤ r i + δ' := by
        have : (ρ j m μ : ℝ) - δ' ≤ r i := by
          have : Nonempty (U i) := ⟨⟨μ, hi⟩⟩
          simp only [hr, NNReal.coe_iInf]
          refine le_ciInf fun x => ?_
          obtain ⟨x, hx⟩ := x
          have ho := w624315 (Sum.inr (j, ⟨m, hm⟩)) i μ hi x hx
          simp only [w459643, Sum.elim_inr, Set.indicator_of_mem hμ,
            Set.indicator_of_mem (hUI i hx)] at ho
          linarith [(abs_le.1 ho).2]
        linarith
      have w718045 : (ρ j m μ : ℝ) ≤ μ := (hρ j m).2 μ hμ
      have w401770 : (0 : ℝ) ≤ ρ j m μ := NNReal.coe_nonneg _
      have hAB : (A m μ : ℝ) - C m μ ≤ w418024 := by
        have h1 : (A m μ : ℝ) ≤ w418024 := by exact_mod_cast hBA m μ
        have h2 : (0 : ℝ) ≤ C m μ := NNReal.coe_nonneg _
        linarith
      have w224122 : (0 : ℝ) ≤ (A m μ : ℝ) - C m μ := by
        have := NNReal.coe_le_coe.2 hCA
        linarith
      have hμp : μ ≤ p := hμ'.2.le
      have w482897 : 0 ≤ w i * μ := mul_nonneg (hw0 i) hμ0.le
      rw [hsμ, hfμ]
      refine ⟨mul_nonneg (hw0 i) (mul_nonneg (hr0 i) hμ0.le), ?_, ?_, ?_⟩
      · calc w i * (r i * μ) = r i * (w i * μ) := by ring
          _ ≤ (ρ j m μ : ℝ) * ((A m μ : ℝ) - C m μ) := mul_le_mul hr1 hw1 w482897 w401770
      · have w866320 : r i * μ ≤ p ^ 2 := by
          have := mul_le_mul (hr1.trans (w718045.trans hμp)) hμp hμ0.le (by linarith)
          nlinarith
        calc (ρ j m μ : ℝ) * ((A m μ : ℝ) - C m μ) ≤ (r i + δ') * ((A m μ : ℝ) - C m μ) :=
              mul_le_mul_of_nonneg_right w367731 w224122
          _ = r i * ((A m μ : ℝ) - C m μ) + δ' * ((A m μ : ℝ) - C m μ) := by ring
          _ ≤ r i * ((w i + δ') * μ) + δ' * w418024 :=
              add_le_add (mul_le_mul_of_nonneg_left w503105 (hr0 i)) (mul_le_mul_of_nonneg_left hAB w472162)
          _ = w i * (r i * μ) + δ' * (r i * μ) + δ' * w418024 := by ring
          _ ≤ w i * (r i * μ) + δ' * p ^ 2 + δ' * w418024 := by
              linarith [mul_le_mul_of_nonneg_left w866320 w472162]
          _ = w i * (r i * μ) + δ' * (p ^ 2 + w418024) := by ring
      · calc (ρ j m μ : ℝ) * ((A m μ : ℝ) - C m μ) ≤ p * w418024 :=
              mul_le_mul (w718045.trans hμp) hAB w224122 (by linarith)
          _ = w418024 * p := by ring
    · have w029106 : f μ = 0 := by simp only [hf, w883580.v036057, Set.indicator_of_notMem hμ, NNReal.coe_zero, zero_mul]
      have hs0 : s μ = 0 := by
        simp only [hs]
        refine Finset.sum_eq_zero   fun i _ => ?_
        have hi : μ ∉ U i := fun    h => hμ (hUI i h)
        simp only [w868153, Set.indicator_of_notMem hi, NNReal.coe_zero, mul_zero]
      rw [w029106, hs0]
      refine ⟨le_rfl, le_rfl, ?_,   by positivity⟩
      simp only [zero_add]
      positivity
  have : IsFiniteMeasure (w099946 p) := by
    constructor
    unfold w099946
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    calc ∫⁻ μ in Set.Ico (1 : ℝ) p, ENNReal.ofReal μ⁻¹ ≤ ∫⁻ _μ in Set.Ico (1 : ℝ) p, 1 :=
          setLIntegral_mono measurable_const fun μ hμ => ENNReal.ofReal_le_one.2 (inv_le_one_of_one_le₀ hμ.1)
      _ < ⊤ := by simp [Real.volume_Ico]
  have w187845 : Measurable f :=
    (((hρ j m).1.indicator w196553).coe_nnreal_real).mul
      (((show Measurable (A m - C m) from (hA.1 m).sub (hC.1 m)).indicator w196553).coe_nnreal_real)
  have mU : ∀ i, Measurable fun μ => (w868153 (U i) μ : ℝ) := fun i =>
    (measurable_real_toNNReal.indicator (w262958 i)).coe_nnreal_real
  have iU : ∀ i, Integrable (fun μ => (w868153 (U i) μ : ℝ)) (w099946 p) := by
    intro i
    refine (integrable_const (p : ℝ)).mono' (mU i).aestronglyMeasurable (ae_of_all _ fun μ => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (NNReal.coe_nonneg _)]
    unfold w868153
    by_cases h : μ ∈ U i
    · rw [Set.indicator_of_mem h]
      have h' := hUI i h
      rw [w743437] at h'
      rw [Real.coe_toNNReal _ (by linarith [h'.1])]
      exact h'.2.le
    · rw [Set.indicator_of_notMem h]
      simp
  have w769206 : ∀ i, Integrable (fun μ => w i * (r i * (w868153 (U i) μ : ℝ))) (w099946 p) :=
    fun i => ((iU i).const_mul _).const_mul _
  have w609057 : Integrable s (w099946 p) := integrable_finsetSum _ fun i _ => w769206 i
  have w768789 : Integrable f (w099946 p) := by
    refine (integrable_const ((w418024 : ℝ) * p)).mono' w187845.aestronglyMeasurable (ae_of_all _ fun μ => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg ((w167635 μ).1.trans (w167635 μ).2.1)]
    exact (w167635 μ).2.2.2
  set M : ℝ := (w099946 p).real Set.univ with hM
  have w646646 : 0 ≤ M := measureReal_nonneg
  have hL : w025060 p (w883580.v036057 p (ρ j m)) (w883580.v036057 p (A m - C m)) = ∫ μ, f μ ∂w099946 p := rfl
  have hS : ∫ μ, s μ ∂w099946 p = ∑ i, w i * (r i * w254600 p (w868153 (U i))) := by
    simp only [hs]
    rw [integral_finsetSum _ fun i _ => w769206 i]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_const_mul, integral_const_mul]
    rfl
  have w862524 : ∫ μ, s μ ∂w099946 p ≤ ∫ μ, f μ ∂w099946 p := integral_mono w609057 w768789 fun μ => (w167635 μ).2.1
  have w147088 : ∫ μ, f μ ∂w099946 p ≤ ∫ μ, s μ ∂w099946 p + δ' * (p ^ 2 + w418024) * M := by
    have : ∫ μ, f μ ∂w099946 p ≤ ∫ μ, (s μ + δ' * (p ^ 2 + w418024)) ∂w099946 p :=
      integral_mono w768789 (w609057.add (integrable_const (δ' * (p ^ 2 + w418024)))) fun μ => (w167635 μ).2.2.1
    rw [integral_add w609057 (integrable_const _), integral_const, smul_eq_mul] at this
    linarith
  have w493937 : ∫ μ, f μ ∂w099946 p ≤ w418024 * p * M := by
    have := integral_mono w768789 (integrable_const ((w418024 : ℝ) * p)) fun μ => (w167635 μ).2.2.2
    rw [integral_const, smul_eq_mul] at this
    linarith
  have hS0 : 0 ≤ ∫ μ, s μ ∂w099946 p := integral_nonneg fun μ => (w167635 μ).1
  have hsum : ∑ i, (w781501 n U A C m i : ℝ) * (((⨅ μ : U i, ρ j m μ : ℝ≥0) : ℝ) * w254600 p (w868153 (U i)) *
      (1 - (2 * n + 2) * ε - (2 * n + 3) * δ')) =
      (1 - (2 * n + 2) * ε - (2 * n + 3) * δ') * ∫ μ, s μ ∂w099946 p := by
    rw [hS, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [hw, hr]
    ring
  rw [hL, hsum]
  set L := ∫ μ, f μ ∂w099946 p with w842274
  set S := ∫ μ, s μ ∂w099946 p with w677583
  have h1 : (1 - 4 * n * ε) * L ≤ (1 - 4 * n * ε) * S + (L - S) := by
    have : 0 ≤ 4 * n * ε * (L - S) := mul_nonneg (by positivity) (by linarith)
    nlinarith
  have h2 : (1 - 4 * n * ε) * S ≤ (1 - (2 * n + 2) * ε) * S := by
    have : 0 ≤ (2 * n - 2) * ε * S := mul_nonneg (mul_nonneg (by linarith) hε0) hS0
    nlinarith
  have h3 : (2 * n + 3) * δ' * S ≤ (2 * n + 3) * w418024 * p ^ 2 * M * δ' := by
    have hSp : S ≤ w418024 * p ^ 2 * M := by
      have : w418024 * p * M ≤ w418024 * p ^ 2 * M := by
        have : (p : ℝ) ≤ p ^ 2 := by nlinarith
        have := mul_le_mul_of_nonneg_left this w465735
        exact mul_le_mul_of_nonneg_right this w646646
      linarith
    have := mul_le_mul_of_nonneg_left hSp (show (0 : ℝ) ≤ (2 * n + 3) * δ' by positivity)
    nlinarith
  have h4 : δ' * (p ^ 2 + w418024) * M ≤ (1 + 4 * n) * (p ^ 2 + w418024 * p) * M * δ' := by
    have hc : (p : ℝ) ^ 2 + w418024 ≤ (1 + 4 * n) * (p ^ 2 + w418024 * p) := by
      have : (w418024 : ℝ) ≤ w418024 * p := le_mul_of_one_le_right w465735 hp1
      nlinarith
    have := mul_le_mul_of_nonneg_right hc (mul_nonneg w646646 w472162)
    nlinarith
  nlinarith

end w883580.Cone.w307353
