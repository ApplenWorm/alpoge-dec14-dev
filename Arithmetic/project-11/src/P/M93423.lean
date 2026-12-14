import P.M88220
import Mathlib.FieldTheory.SplittingField.Construction
import Mathlib.Analysis.Complex.Polynomial.Basic

section

noncomputable section
namespace w403962.w179356
open w439130 w439130.V w439130.V.w704960
namespace w018697
open w439130.V.w704960.w018697

open Polynomial

theorem w083506 : w018697.w572647 := by
  classical
  intro x d hx hd
  set P := minpoly ℚ x with w799076
  let F := P.SplittingField
  have hP : P.Monic := minpoly.monic hx
  have hsep : P.Separable := (minpoly.irreducible hx).separable
  let Q := P.map (algebraMap ℚ F)
  have hsplit : Splits Q := SplittingField.splits P
  have w622330 : Q.roots.Nodup := nodup_roots hsep.map
  have hcard : Multiset.card Q.roots = Q.natDegree := hsplit.natDegree_eq_card_roots.symm
  have w308868 : Q.natDegree = d := by rw [natDegree_map, hd]
  have w728137 : (Q.roots.map fun r => X - C r).prod = Q :=
    prod_multiset_X_sub_C_of_monic_of_roots_card_eq (hP.map _) hcard
  let S := Q.roots.toFinset
  have hS : Fintype.card S = d := by
    rw [Fintype.card_coe, Multiset.toFinset_card_of_nodup w622330, hcard, w308868]
  let e : Fin d ≃ S := (Fintype.equivFinOfCardEq hS).symm
  have : NumberField F := ⟨⟩
  refine ⟨F, inferInstance, inferInstance, (IsAlgClosed.lift : F →ₐ[ℚ] ℂ).toRingHom,
      fun a => (e a : F),
    Subtype.val_injective.comp e.injective, ?_⟩
  change Q = _
  rw [Equiv.prod_comp e (fun r : S => X - C (r : F)), Finset.prod_coe_sort S (fun r => X - C r),
    Finset.prod_eq_multiset_prod, Multiset.toFinset_val, w622330.dedup, w728137]

end w403962.w179356.w018697
