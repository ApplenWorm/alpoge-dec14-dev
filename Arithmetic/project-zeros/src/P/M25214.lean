module

public import P.M70660

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.w541013.w777362
open w357961 w357961.w080701 w903466 v767560 w883580 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w815770 (E : w541013 L) {r q : ℕ} (σ : ℕ → ℝ) (X : w131897 → w778835 E.w.D q)
    (V : w131897 → w778835 E.w.D (E.P ^ r)) (hσ : Antitone σ) (h0 : ∀ j, r ≤ j → σ j = 0) (hA : ∀ j, σ j ≤ E.A)
    {δ : ℝ} (w522544 : 0 ≤ δ) (hδ : ∀ j < r, dist (w851296 E.w.W (E.v163401 (j + 1) X)) (w851296 E.w.W (w493776 E (j + 1) V)) ≤ δ) :
    dist (E.v911147 σ r X) (w266143 E σ V) ≤ E.A * δ := by
  unfold w541013.v911147 w266143
  refine (w121177 _ _ _).trans ?_
  have hΔ : ∀ a, (((σ a - σ (a + 1)).toNNReal : ℝ≥0) : ℝ) = σ a - σ (a + 1) :=
    fun a => Real.coe_toNNReal _ (sub_nonneg.2 (hσ (Nat.le_succ a)))
  calc ∑ j ∈ Finset.range r, dist ((σ j - σ (j + 1)).toNNReal • w851296 E.w.W (E.v163401 (j + 1) X))
          ((σ j - σ (j + 1)).toNNReal • w851296 E.w.W (w493776 E (j + 1) V))
      ≤ ∑ j ∈ Finset.range r, (σ j - σ (j + 1)) * δ := by
        refine Finset.sum_le_sum fun j hj => ?_
        rw [w903466.v039638, hΔ]
        exact mul_le_mul_of_nonneg_left (hδ j (Finset.mem_range.1 hj)) (sub_nonneg.2 (hσ (Nat.le_succ j)))
    _ = (σ 0 - σ r) * δ := by
        rw [← Finset.sum_mul, Finset.range_eq_Ico, w886015 σ (Nat.zero_le r)]
    _ ≤ E.A * δ := by
        rw [h0 r le_rfl, sub_zero]
        exact mul_le_mul_of_nonneg_right (hA 0) w522544

theorem w440029 (E : w541013 L) {r q : ℕ} (σ : ℕ → ℝ) (X : w131897 → w778835 E.w.D q)
    (V : w131897 → w778835 E.w.D (E.P ^ r)) (hσ : Antitone σ) (h0 : ∀ j, r ≤ j → σ j = 0) (hA : ∀ j, σ j ≤ E.A)
    (hU : w369767 V) {δ : ℝ} (w522544 : 0 ≤ δ)
    (hδ : ∀ j < r, dist (w851296 E.w.W (E.v163401 (j + 1) X)) (w851296 E.w.W (w493776 E (j + 1) V)) ≤ δ) :
    w225675 (E.v911147 σ r X) ^ 2 ≤
      Fintype.card E.w.D * Real.log (E.P : ℝ) * ∑ j ∈ Finset.range r, σ j ^ 2 +
        E.A * δ * (2 * Real.sqrt (Fintype.card E.w.D * Real.log (E.P : ℝ) * ∑ j ∈ Finset.range r, σ j ^ 2) +
          E.A * δ) := by
  set B := Fintype.card E.w.D * Real.log (E.P : ℝ) * ∑ j ∈ Finset.range r, σ j ^ 2 with hB
  have hC := w006627 E σ hσ h0 hU
  have hd := w815770 E σ X V hσ h0 hA w522544 hδ
  have w143865 : 0 ≤ w225675 (w266143 E σ V) := dist_nonneg
  have hB0 : 0 ≤ B := (sq_nonneg _).trans hC
  have hs : w225675 (w266143 E σ V) ≤ Real.sqrt B := Real.le_sqrt_of_sq_le hC
  have ht : w225675 (E.v911147 σ r X) ≤ Real.sqrt B + E.A * δ := by
    have := dist_triangle (E.v911147 σ r X) (w266143 E σ V) 0
    unfold w225675
    linarith [show dist (w266143 E σ V) 0 = w225675 (w266143 E σ V) from rfl]
  have hP0 : 0 ≤ w225675 (E.v911147 σ r X) := dist_nonneg
  have hsq : Real.sqrt B ^ 2 = B := Real.sq_sqrt hB0
  have w582487 : 0 ≤ (E.A : ℝ) * δ := mul_nonneg E.A.2 w522544
  calc w225675 (E.v911147 σ r X) ^ 2 ≤ (Real.sqrt B + E.A * δ) ^ 2 := pow_le_pow_left₀ hP0 ht 2
    _ = B + E.A * δ * (2 * Real.sqrt B + E.A * δ) := by rw [add_sq, hsq]; ring

end w920300.w541013.w777362

end
