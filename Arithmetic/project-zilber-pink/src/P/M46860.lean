import P.M52665

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace w581521.Z.w117227
open Matrix MvPolynomial Filter Topology w581521.H
open w810138.F (w340002 v343061)
open w228282 (w978083)
open w228282.w642562 (w958879 w909225)
open Module (finrank)
theorem w657967 : Countable w340002 := ((Algebraic.countable ℚ ℂ).mono fun _ h => mem_algebraicClosure_iff.1 h).to_subtype
theorem w012919 {s : Set ℂ} {F : Subfield ℂ} (hs : s ⊆ F) {t : ℂ} (h : IsAlgebraic (Algebra.adjoin ℚ s) t) : IsAlgebraic F t := by
  have q : ∀ q : ℚ, algebraMap ℚ ℂ q ∈ F := fun q => by rw [eq_ratCast]; exact SubfieldClass.ratCast_mem F q
  have le : Algebra.adjoin ℚ s ≤ (F.toIntermediateField q).toSubalgebra := Algebra.adjoin_le hs
  exact h.ringHom_of_comp_eq ((algebraMap (Algebra.adjoin ℚ s) ℂ).codRestrict F fun a => le a.2) (RingHom.id ℂ)
    (fun a b e => Subtype.ext (congrArg (fun x : F => (x : ℂ)) e)) (RingHom.ext fun _ => rfl)

end w581521.Z.w117227
