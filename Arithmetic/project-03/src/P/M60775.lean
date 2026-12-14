module
public import P.M28601
public import P.M06258

@[expose] public section

noncomputable section
namespace w439130.v262029.w988133.v645707.w049159
open MvPolynomial w439130.V w439130.V.w618655
open Fintype (card)

namespace v602443

private theorem v959991 {γ ι J S : Type} {α : J → Type} (c : γ → S) (u : ι → S) (w : (Σ j, α j) → S) (j : J) :
    Sum.elim c (Sum.elim u w) ∘ Sum.map id (Sum.map id (Sigma.mk j)) = Sum.elim c (Sum.elim u (w ∘ Sigma.mk j)) := by
  funext x
  rcases x with x | x | x <;> rfl

end v602443

theorem w057904 : w249130 := by
  refine ⟨?_, ?_, ?_⟩
  · rintro γ ι P b b' hb ⟨α, κ, hα, hκ, Y, hcard, hY, hP⟩
    exact ⟨α, κ, hα, hκ, Y, hcard.trans hb, fun i => w450958.w586498 hb (hY i), hP⟩
  · rintro γ ι P Q b hPQ ⟨α, κ, hα, hκ, Y, hcard, hY, hP⟩
    exact ⟨α, κ, hα, hκ, Y, hcard, hY, fun S _ _ c u => (hPQ S c u).symm.trans (hP S c u)⟩
  · intro γ ι J _ P b h
    choose α κ hα hκ Y hcard hY hP using h
    refine ⟨Σ j, α j, Σ j, κ j, inferInstance, inferInstance,
      fun i => rename (Sum.map id (Sum.map id (Sigma.mk i.1))) (Y i.1 i.2), ?_, ?_, ?_⟩
    · rw [Fintype.card_sigma]
      calc ∑ j, card (α j) ≤ ∑ _j : J, b := Finset.sum_le_sum fun j _ => hcard j
        _ = card J * b := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
        _ ≤ (card J + 1) * b := Nat.mul_le_mul_right _ (Nat.le_succ _)
    · intro i
      exact w450958.w586498 (Nat.le_mul_of_pos_left b (Nat.succ_pos _))
        (w450958.w903527 (hY i.1 i.2) _)
    · intro S _ _ c u
      refine (forall_congr' fun j => hP j S c u).trans ⟨fun h => ?_, fun ⟨w, hw⟩ j => ?_⟩
      · choose w hw using h
        refine ⟨fun x => w x.1 x.2, fun i => ?_⟩
        rw [aeval_rename, v602443.v959991]
        exact hw i.1 i.2
      · refine ⟨w ∘ Sigma.mk j, fun i => ?_⟩
        have hi := hw ⟨j, i⟩
        rwa [aeval_rename, v602443.v959991] at hi

end w439130.v262029.w988133.v645707.w049159
