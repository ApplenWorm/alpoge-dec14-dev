module
public import P.M10878
public import P.M50291
public import P.M51932

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w883580.Cone.w885806
open w357961 w357961.w080701 w357961.w560388

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] (N : Finset (OnePoint (ZMod p)))

def w306017 (ω : OnePoint (ZMod p) → ℕ → ι → ℝ≥0) (m : ℕ) (i : ι) : ℝ≥0 :=
  Real.toNNReal ((∑ v ∈ N, (2 * min (ω v m i : ℝ) 1 - ω v m i)) - 2)

def w422785 (n : ℕ) (ω : OnePoint (ZMod p) → ℕ → ι → ℝ≥0) : ℕ → ι → ℝ≥0 :=
  fun m i => if m < n then w306017 N ω m i / (1 - 2 * (N.card : ℝ≥0)⁻¹) else 0

def w705425 (n : ℕ) (a c : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0) (U : ι → Set ℝ) (γ : ℕ → ι → ℝ≥0) :
    ℕ → ℝ → ℝ≥0 :=
  fun j μ => w994188 N a c j μ - ((N.card : ℝ≥0)⁻¹ * w626881 U γ j μ +
    ∑ m ∈ (Finset.range n).filter (j < ·), w626881 U γ m μ)

theorem w771551 (hW : w356041) {μ : ℝ} (hμ : μ ∈ v383305 p) : 1 < μ := by
  rw [hW.1 p] at hμ
  exact hμ.1

theorem w196528 (hW : w356041) : MeasurableSet (v383305 p) := by
  rw [hW.1 p]
  exact measurableSet_Ioo

theorem w474399 {a c : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0} {U : ι → Set ℝ}
    {ω : OnePoint (ZMod p) → ℕ → ι → ℝ≥0} (hω : ∀ v ∈ N, ∀ m i, ∀ μ ∈ U i, a v m μ - c v m μ = ω v m i * μ.toNNReal)
    (m : ℕ) (i : ι) {μ : ℝ} (hμ0 : 0 < μ) (hμ : μ ∈ U i) :
    w441589 N (a - c) m μ = w306017 N ω m i * μ.toNNReal := by
  unfold w441589 w306017
  have hd : ∀ v ∈ N, (((a - c) v m μ : ℝ≥0) : ℝ) = ω v m i * μ := by
    intro v w573381
    have : (a - c) v m μ = a v m μ - c v m μ := rfl
    rw [this, hω v w573381 m i μ hμ, NNReal.coe_mul, Real.coe_toNNReal _ hμ0.le]
  have hsum : ∑ v ∈ N, (2 * min (((a - c) v m μ : ℝ≥0) : ℝ) μ - ((a - c) v m μ : ℝ≥0)) =
      μ * ∑ v ∈ N, (2 * min (ω v m i : ℝ) 1 - ω v m i) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v w573381 => ?_
    rw [hd v w573381]
    have : min ((ω v m i : ℝ) * μ) μ = min (ω v m i : ℝ) 1 * μ := by
      rw [min_mul_of_nonneg _ _ hμ0.le, one_mul]
    rw [this]
    ring
  rw [hsum, show μ * (∑ v ∈ N, (2 * min (ω v m i : ℝ) 1 - ω v m i)) - 2 * μ =
      μ * ((∑ v ∈ N, (2 * min (ω v m i : ℝ) 1 - ω v m i)) - 2) by ring, Real.toNNReal_mul hμ0.le, mul_comm]

theorem w822759 {U : ι → Set ℝ} (w563258 : Pairwise (Function.onFun Disjoint U)) (γ : ℕ → ι → ℝ≥0)
    (m : ℕ) {i : ι} {μ : ℝ} (hμ : μ ∈ U i) : w626881 U γ m μ = γ m i * μ.toNNReal := by
  classical
  unfold w626881
  rw [Finset.sum_eq_single i]
  · simp only [w868153, Set.indicator_of_mem hμ]
  · intro i' _ hi'
    have hd : Disjoint (U i') (U i) := w563258 hi'
    have : μ ∉ U i' := fun h => Set.disjoint_left.1 hd h hμ
    simp [w868153, Set.indicator_of_notMem this]
  · intro h
    exact absurd (Finset.mem_univ i) h


structure w875249 (n : ℕ) (a c : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0) (U : ι → Set ℝ)
    (ω : OnePoint (ZMod p) → ℕ → ι → ℝ≥0) : Prop where
  hW : w356041
  ha : ∀ v, w849085 n (a v)
  hc : ∀ v, w849085 n (c v)
  hac : ∀ v i, ∀ μ ∈ v383305 p, c v i μ ≤ a v i μ ∧ a v (i + 1) μ ≤ c v i μ
  hk : 3 ≤ N.card
  w563258 : Pairwise (Function.onFun Disjoint U)
  hUc : ⋃ i, U i = v383305 p
  hω : ∀ v ∈ N, ∀ m i, ∀ μ ∈ U i, a v m μ - c v m μ = ω v m i * μ.toNNReal

theorem w313773 (hk : 3 ≤ N.card) : (2 : ℝ≥0) * (N.card : ℝ≥0)⁻¹ < 1 := by
  rw [← NNReal.coe_lt_coe]
  push_cast
  have hk' : (3 : ℝ) ≤ N.card := by exact_mod_cast hk
  rw [← div_eq_mul_inv, div_lt_one (by linarith)]
  linarith

theorem w474295 (hk : 3 ≤ N.card) :
    ((1 - 2 * (N.card : ℝ≥0)⁻¹ : ℝ≥0) : ℝ) = 1 - 2 * (N.card : ℝ)⁻¹ := by
  rw [NNReal.coe_sub (w313773 N hk).le]
  push_cast
  ring

variable {N} {n : ℕ} {a c : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0} {U : ι → Set ℝ}
  {ω : OnePoint (ZMod p) → ℕ → ι → ℝ≥0}

theorem w585636 (H : w875249 N n a c U ω) (m : ℕ) {μ : ℝ} (hμ : μ ∈ v383305 p) :
    (1 - 2 * (N.card : ℝ≥0)⁻¹) * w626881 U (w422785 N n ω) m μ = w441589 N (a - c) m μ := by
  have hμ1 := w771551 H.hW hμ
  obtain ⟨i, hi⟩ : ∃ i, μ ∈ U i := by
    rw [← H.hUc] at hμ
    exact Set.mem_iUnion.1 hμ
  rw [w822759 H.w563258 _ m hi]
  by_cases hm : m < n
  · rw [w474399 N H.hω m i (by linarith) hi]
    simp only [w422785, if_pos hm]
    have w713276 : (1 - 2 * (N.card : ℝ≥0)⁻¹) ≠ 0 := (tsub_pos_of_lt (w313773 N H.hk)).ne'
    rw [← mul_assoc]
    congr 1
    rw [mul_div_assoc', mul_comm (1 - 2 * (N.card : ℝ≥0)⁻¹) (w306017 N ω m i), mul_div_assoc, div_self w713276, mul_one]
  · have h0 : ∀ v, (((a - c) v m μ : ℝ≥0) : ℝ) = 0 := by
      intro v
      have ha0 : a v m = 0 := (H.ha v).2.2.2 m (not_lt.1 hm)
      have hc0 : c v m = 0 := (H.hc v).2.2.2 m (not_lt.1 hm)
      show ((a v m μ - c v m μ : ℝ≥0) : ℝ) = 0
      rw [ha0, hc0]
      simp
    simp only [w422785, if_neg hm, zero_mul, mul_zero]
    symm
    unfold w441589
    apply Real.toNNReal_of_nonpos
    simp only [h0, min_eq_left (by linarith : (0 : ℝ) ≤ μ), mul_zero, sub_zero, Finset.sum_const_zero]
    linarith

theorem w690552 (H : w875249 N n a c U ω) (j : ℕ) {μ : ℝ} (hμ : μ ∈ v383305 p) :
    (w441589 N (a - c) j μ : ℝ) ≤ ∑ v ∈ N, ((a v j μ : ℝ) + c v j μ) := by
  have hμ1 := w771551 H.hW hμ
  refine (w433824 N (a - c) j (by linarith) H.hk).trans (Finset.sum_le_sum fun v _ => ?_)
  have : (((a - c) v j μ : ℝ≥0) : ℝ) ≤ a v j μ := NNReal.coe_le_coe.2 tsub_le_self
  have h2 : (0 : ℝ) ≤ c v j μ := NNReal.coe_nonneg _
  linarith

theorem w441818 (H : w875249 N n a c U ω) (j : ℕ) {μ : ℝ} (hμ : μ ∈ v383305 p) :
    (w994188 N a c j μ : ℝ) = ((∑ v ∈ N, ((a v j μ : ℝ) + c v j μ)) - w441589 N (a - c) j μ) / 2 := by
  have hle : w441589 N (a - c) j μ ≤ ∑ v ∈ N, (a v j μ + c v j μ) := by
    rw [← NNReal.coe_le_coe]
    push_cast
    exact w690552 H j hμ
  unfold w994188 w883580.v036057
  rw [Set.indicator_of_mem hμ, NNReal.coe_div, NNReal.coe_sub hle]
  push_cast
  ring

theorem w121574 (H : w875249 N n a c U ω) (j : ℕ) {μ : ℝ} (hμ : μ ∈ v383305 p) :
    (w418272 N a c j μ : ℝ) = ((∑ v ∈ N, ((a v j μ : ℝ) + c v j μ)) + w441589 N (a - c) j μ) / 2 := by
  unfold w418272 w883580.v036057
  rw [Set.indicator_of_mem hμ, NNReal.coe_div]
  push_cast
  ring

end w883580.Cone.w885806
