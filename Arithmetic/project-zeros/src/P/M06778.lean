module
public import P.M18644

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w920300.w047857.w644876
open w357961 w357961.w560388 w920300.w047857

variable {p : ℕ} [Fact p.Prime] {U : Set ℝ} {n r : ℕ} {c : Fin (r + 1) → ℕ → ℝ≥0}

omit [Fact p.Prime] in
private lemma w723703 (hUI : U ⊆ v383305 p) {f : ℝ → ℝ≥0} (hf : ∀ μ ∉ U, f μ = 0) :
    w883580.v036057 p f = f := by
  funext μ
  unfold w883580.v036057
  by_cases h : μ ∈ v383305 p
  · exact Set.indicator_of_mem h f
  · rw [Set.indicator_of_notMem h, hf μ fun hu => h (hUI hu)]

omit [Fact p.Prime] in
private lemma w933286 (x : ℝ≥0) : ∀ μ ∉ U, (x • w868153 U) μ = 0 := by
  intro μ hμ
  simp [w868153, Set.indicator_of_notMem hμ]

private lemma w982978 (hUI : U ⊆ v383305 p) (a b : ℝ≥0) :
    w025060 p (w883580.v036057 p (a • w868153 U)) (w883580.v036057 p (b • w868153 U)) =
      (a : ℝ) * b * w025060 p (w868153 U) (w868153 U) := by
  rw [w723703 hUI (w933286 a), w723703 hUI (w933286 b), w025060, w025060,
    ← integral_const_mul]
  congr 1
  funext μ
  simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
  ring

private lemma w402908 (hUI : U ⊆ v383305 p) (b : ℝ≥0) :
    w025060 p (w883580.v036057 p (b • w868153 U)) (w883580.v036057 p fun μ => μ.toNNReal) =
      (b : ℝ) * w025060 p (w868153 U) (w868153 U) := by
  rw [w723703 hUI (w933286 b), w025060, w025060, ← integral_const_mul]
  congr 1
  funext μ
  by_cases hμ : μ ∈ U
  · have hI : μ ∈ v383305 p := hUI hμ
    simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul, w883580.v036057, Set.indicator_of_mem hI, w868153,
      Set.indicator_of_mem hμ]
    ring
  · simp [w868153, Set.indicator_of_notMem hμ]

theorem w066037 (hU : MeasurableSet U) (hUI : U ⊆ v383305 p) (hc : w228431 n c) :
    w183652 p n (v993865 r n (w868153 U)) (w908345 c U) -
        w183652 p n (fun i : Fin (r + 1) => (i : ℕ) • w883580.Cone.w398937 n (w868153 U)) (w908345 c U) =
      w852782 p n (w908345 c U) := by
  set I : ℝ := w025060 p (w868153 U) (w868153 U) with hI
  unfold w183652 w883580.Cone.v376252 v993865 w908345 w852782
  have h1 : ∀ (k : ℕ) (i : Fin (r + 1)), ∑ j ∈ Finset.range n,
      w025060 p (w883580.v036057 p ((k • w883580.Cone.w398937 n (w868153 U)) j)) (w883580.v036057 p (c i j • w868153 U)) =
        (k : ℝ) * ∑ j ∈ Finset.range n, ((c i j : ℝ) * I) := by
    intro k i
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjn : j < n := Finset.mem_range.mp hj
    have hk : (k • w883580.Cone.w398937 n (w868153 U)) j = (k : ℝ≥0) • w868153 U := by
      simp [w883580.Cone.w398937, hjn, Nat.cast_smul_eq_nsmul]
    rw [hk, w982978 hUI]
    push_cast
    ring
  have h2 : ∀ i : Fin (r + 1), ∑ j ∈ Finset.range n,
      w025060 p (w883580.v036057 p (c i j • w868153 U)) (w883580.v036057 p fun μ => μ.toNNReal) =
        ∑ j ∈ Finset.range n, ((c i j : ℝ) * I) := by
    intro i
    exact Finset.sum_congr rfl fun j _ => w402908 hUI (c i j)
  simp only [h1, h2]
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hir : (i : ℕ) ≤ r := Nat.lt_succ_iff.mp i.is_lt
  rw [Nat.cast_sub hir, w687699]
  ring

end w920300.w047857.w644876
