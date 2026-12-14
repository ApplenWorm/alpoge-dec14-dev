module

public import P.M41141
public import P.M80661
import P.M80052
import P.M01645
import P.M90789

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w920300.v795985.w321098
open w357961 w357961.w080701 w357961.w560388 w903466 v767560 w920300.w047857 w920300.v795985

variable {p : ℕ} [Fact p.Prime] {W : w630197 p} [W.IsDense] {D : v873289 W} (S : w911996 D) {n : ℕ}

variable {r m k : ℕ} {ϖ : ℝ≥0} {f : ℝ → ℕ}

private theorem w094409 (r F : ℕ) :
    ∑ i ∈ Finset.range (r + 1), ∑ j ∈ Finset.range F, (r - (i + j)) =
      ∑ i ∈ Finset.range (r + 1), ∑ j ∈ Finset.range F, (i + j + 1 - F) := by
  rw [← Finset.sum_range_reflect (fun i => ∑ j ∈ Finset.range F, (r - (i + j))) (r + 1)]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [← Finset.sum_range_reflect (fun j => r - (r + 1 - 1 - i + j)) F]
  refine Finset.sum_congr rfl fun j hj => ?_
  simp only [Finset.mem_range] at hi hj
  omega

private theorem w690842 (r F : ℕ) :
    ∑ i ∈ Finset.range (r + 1), ∑ j ∈ Finset.range F, (5 * r + (r - (i + j)) - (i + j + 1 - F)) =
      5 * r * (r + 1) * F := by
  have hB : ∑ i ∈ Finset.range (r + 1), ∑ j ∈ Finset.range F,
      ((5 * r + (r - (i + j)) - (i + j + 1 - F)) + (i + j + 1 - F)) =
      ∑ i ∈ Finset.range (r + 1), ∑ j ∈ Finset.range F, (5 * r + (r - (i + j))) := by
    refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
    simp only [Finset.mem_range] at hi hj
    omega
  simp only [Finset.sum_add_distrib] at hB
  rw [w094409 r F] at hB
  simp only [Finset.sum_const, Finset.card_range, smul_eq_mul] at hB
  have h2 : (r + 1) * (F * (5 * r)) = 5 * r * (r + 1) * F := by ring
  omega

omit [Fact p.Prime] in
private theorem w051989 {g : ℝ → ℝ≥0} (hg : Measurable g) (C : ℝ≥0) (hC : ∀ μ, g μ ≤ C) :
    Integrable (fun μ => (g μ : ℝ)) (w099946 p) := by
  refine (integrable_const (C : ℝ)).mono' ?_ (ae_of_all _ fun μ => ?_)
  · exact (measurable_coe_nnreal_real.comp hg).aestronglyMeasurable
  · rw [Real.norm_eq_abs, NNReal.abs_eq, NNReal.coe_le_coe]
    exact hC μ

omit [Fact p.Prime] in
private theorem w014945 {g : ℝ → ℝ≥0} (hf : w533285 p n ϖ f) (hg : ∀ μ, f μ = 0 → g μ = 0) :
    w883580.v036057 p g = g := by
  funext μ
  unfold w883580.v036057
  by_cases h : μ ∈ v383305 p
  · exact Set.indicator_of_mem h g
  · have h0 : f μ = 0 := hf.w695988 μ fun hμ => h (hf.w551077 hμ)
    simp [Set.indicator, h, hg μ h0]

theorem w216873 (hf : w533285 p n ϖ f) : w790473 p n (w229600 r f) = 5 * r * (r + 1) * w883580.Cone.v296260 p n (v777704 f) := by
  classical
  have w459353 : ∀ (i : Fin (r + 1)) (j : ℕ), Measurable (w229600 r f i j) := fun i j =>
    (measurable_from_nat (f := fun k : ℕ => if j < k then
      ((5 * r + (r - ((i : ℕ) + j)) - ((i : ℕ) + j + 1 - k) : ℕ) : ℝ≥0) else 0)).comp hf.measurable
  have w763151 : ∀ j : ℕ, Measurable (v777704 f j) := fun j =>
    (measurable_from_nat (f := fun k : ℕ => if j < k then (1 : ℝ≥0) else 0)).comp hf.measurable
  have w251034 : ∀ (i : Fin (r + 1)) (j : ℕ), w883580.v036057 p (w229600 r f i j) = w229600 r f i j := fun i j =>
    w014945 hf fun μ h0 => by simp [w229600, h0]
  have w344235 : ∀ j : ℕ, w883580.v036057 p (v777704 f j) = v777704 f j := fun j =>
    w014945 hf fun μ h0 => by simp [v777704, h0]
  have w153368 : ∀ (i : Fin (r + 1)) (j : ℕ), Integrable (fun μ => (w229600 r f i j μ : ℝ)) (w099946 p) :=
    fun i j => w051989 (w459353 i j) (6 * r) fun μ => by
      unfold w229600
      split_ifs
      · have : 5 * r + (r - ((i : ℕ) + j)) - ((i : ℕ) + j + 1 - f μ) ≤ 6 * r := by omega
        exact_mod_cast this
      · simp
  have w649277 : ∀ j : ℕ, Integrable (fun μ => (v777704 f j μ : ℝ)) (w099946 p) :=
    fun j => w051989 (w763151 j) 1 fun μ => by unfold v777704; split_ifs <;> simp
  have hL : w790473 p n (w229600 r f) =
      ∫ μ, ∑ i : Fin (r + 1), ∑ j ∈ Finset.range n, (w229600 r f i j μ : ℝ) ∂w099946 p := by
    simp only [w790473, w883580.Cone.v296260, w251034]
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => w153368 i j]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun j _ => w153368 i j]
    rfl
  have hR : w883580.Cone.v296260 p n (v777704 f) =
      ∫ μ, ∑ j ∈ Finset.range n, (v777704 f j μ : ℝ) ∂w099946 p := by
    simp only [w883580.Cone.v296260, w344235]
    rw [integral_finsetSum _ fun j _ => w649277 j]
    rfl
  rw [hL, hR, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun μ => ?_)
  have hF : f μ ≤ n := hf.le μ
  have w908846 : ∀ i : Fin (r + 1), ∑ j ∈ Finset.range n, (w229600 r f i j μ : ℝ) =
      ((∑ j ∈ Finset.range (f μ), (5 * r + (r - ((i : ℕ) + j)) - ((i : ℕ) + j + 1 - f μ)) : ℕ) : ℝ) := by
    intro i
    rw [← Finset.sum_range_add_sum_Ico _ hF, Nat.cast_sum]
    have h0 : ∑ j ∈ Finset.Ico (f μ) n, (w229600 r f i j μ : ℝ) = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      have : ¬ j < f μ := by simp only [Finset.mem_Ico] at hj; omega
      simp [w229600, this]
    rw [h0, add_zero]
    refine Finset.sum_congr rfl fun j hj => ?_
    have : j < f μ := Finset.mem_range.mp hj
    simp only [w229600, this, ↓reduceIte, NNReal.coe_natCast]
  have hG : ∑ j ∈ Finset.range n, (v777704 f j μ : ℝ) = (f μ : ℝ) := by
    rw [← Finset.sum_range_add_sum_Ico _ hF]
    have h0 : ∑ j ∈ Finset.Ico (f μ) n, (v777704 f j μ : ℝ) = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      have : ¬ j < f μ := by simp only [Finset.mem_Ico] at hj; omega
      simp [v777704, this]
    rw [h0, add_zero]
    rw [Finset.sum_congr rfl fun j hj => (by simp [v777704, Finset.mem_range.mp hj] : (v777704 f j μ : ℝ) = 1)]
    simp
  simp only [w908846, hG]
  rw [← Nat.cast_sum, Fin.sum_univ_eq_sum_range
    (fun i => ∑ j ∈ Finset.range (f μ), (5 * r + (r - (i + j)) - (i + j + 1 - f μ))) (r + 1),
    w690842 r (f μ)]
  push_cast
  ring

end w920300.v795985.w321098
