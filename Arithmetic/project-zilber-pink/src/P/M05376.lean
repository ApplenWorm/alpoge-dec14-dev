module
public import P.M16644
public import P.M03773

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace w883580.Field
open w357961 w357961.w080701 w903466

namespace w468510
open Ext
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L)

theorem w237230 {k : ℕ} {A : Fin k → h.W.M.Sub Unit} (hA : h.w569171 k A) (x : h.W.M.F) :
    ∑ j, w530770 x (w560912.v777704 (A j)) = x.v463997 := by
  have hj : ∀ j, w530770 x (w560912.v777704 (A j)) =
      ∫ a, (w357961.w919496.val (A j ⊓ x.step a) - if a ≤ 0 then w357961.w919496.val (A j) else 0) := by
    intro j
    rw [w903466.w044525]
    exact w357961.w560912.w047084.w881173 (A j) x
  simp_rw [hj]
  rw [← MeasureTheory.integral_finset_sum _
    (fun j _ => w357961.w560912.w047084.w164374 (A j) x)]
  rw [← w357961.w560912.w047084.w259590 x, w357961.w560912.w047084.w881173]
  congr 1
  funext a
  rw [Finset.sum_sub_distrib]
  have h1 : ∑ j, w357961.w919496.val (A j ⊓ x.step a) = w357961.w919496.val ((⊤ : h.W.M.Sub Unit) ⊓ x.step a) := by
    simp only [w322504.w230914, top_inf_eq]
    rw [← hA.sum (x.step a)]
    exact Finset.sum_congr rfl fun j _ => by rw [inf_comm]
  have h2 : ∑ j, w357961.w919496.val (A j) = w357961.w919496.val (⊤ : h.W.M.Sub Unit) := by
    simp only [w322504.w230914]
    rw [← hA.sum ⊤]
    exact Finset.sum_congr rfl fun j _ => by rw [top_inf_eq]
  rw [h1]
  split_ifs with ha
  · rw [h2]
  · simp

end w468510

end w883580.Field
