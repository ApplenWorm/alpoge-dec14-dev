import P.M46057
import P.M45332

set_option autoImplicit false
namespace w803620.w186228
open MvPolynomial

theorem fin (w676138 : w803620.w846000) (w269440 : w803620.w866873) (eta : w803620.w584885) (w499190 : w803620.w681056) : w803620.w383877 := by
  intro Ω R _ _ _ _ _ κ _ _ y D f
  refine w194628 (fun O i t o q z p => ?_) w676138 w269440 eta w499190 f
  have p' : O.valuation (Function.update y i t i) < 1 := by rwa [Function.update_self]
  have q' : ∀ P : MvPolynomial κ Ω, P ≠ 0 → i ∉ P.vars → O.valuation (aeval (Function.update y i t) P) = 1 := fun P n v => by
    refine Eq.trans (congrArg _ ?_) (q P n v)
    rw [aeval_eq_eval₂Hom, aeval_eq_eval₂Hom]
    exact eval₂Hom_congr' rfl (fun j m _ => Function.update_of_ne (fun e : j = i => v (e ▸ m)) _ _) rfl
  refine ⟨(v777704 (O := O) (i := i) (fun c => ?_) (fun j => ?_) (by rwa [Function.update_self]) p' fun P n => ?_).isTranscendenceBasis_of_trdeg_le_of_finite
    f.tb.cardinalMk_eq_trdeg.ge, p', q'⟩
  · have h := o (C c)
    rwa [aeval_C, O.valuation_le_one_iff] at h
  · by_cases n : j = i
    · rw [n]
      exact (O.valuation_le_one_iff _).1 p'.le
    · have h := o (X j)
      rw [Function.update_of_ne n]
      rwa [aeval_X, O.valuation_le_one_iff] at h
  · have h := q' (rename Subtype.val P) (fun e => n (rename_injective _ Subtype.val_injective (e.trans (map_zero _).symm))) fun m => by
      obtain ⟨j, -, e⟩ := mem_vars_rename _ _ m
      exact j.2 e
    rwa [aeval_rename] at h

end w803620.w186228
