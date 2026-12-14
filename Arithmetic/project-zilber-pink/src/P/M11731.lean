module
public import P.M25131
public import P.M83406
public import P.M54655
public import P.M54693
public import P.M24916

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace w883580.Field
open w357961

namespace w816423
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : v166225 L)

theorem w591650 {k : ℕ} (E : h.w555175 k) :
    h.W.v968609 (w982506.lam E.z E.R) ∧ -h.w445346 (w982506.lam E.z E.R) ≤ ∑ v, h.v319926 (E.z v) := by
  have hw : ∀ i : w982506.w775258 E.R, h.W.v968609 ((E.z i.1).step (E.R i.1 - i.2)) :=
    fun i => (E.fin i.1).2 _
  refine ⟨w904492.w689281.w739496 hw, le_of_eq ?_⟩
  unfold w982506.lam
  rw [h.w488049 _ hw, Fintype.sum_sigma, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [w569962.w464840 (E.fin v) (E.int v), w982506.w988747 (E.R v)
    (fun a => h.w445346 ((E.z v).step a)), Fin.sum_univ_eq_sum_range
    (fun j => h.w445346 ((E.z v).step ((E.R v : ℝ) - (j : ℝ)))) (2 * E.R v)]

end w816423

end w883580.Field
