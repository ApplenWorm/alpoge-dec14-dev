module
public import P.M04836

@[expose] public section

noncomputable section
namespace w439130.v262029.w374723.Field.v155653
open MvPolynomial w439130.V w439130.V.w618655 w439130.V.w618655.Field
open Fintype (card)

namespace w071344

theorem w496146 {G : ℕ → ℕ} (hG : w767388 G) {i j : ℕ} (hij : i ≤ j) (b : ℕ) :
    G^[i] b ≤ G^[j] b := by
  have w759487 : id ≤ G := fun b =>
    calc b ≤ b + 2 := Nat.le_add_right b 2
      _ ≤ (b + 2) ^ (b + 2) := Nat.le_self_pow (by omega) _
      _ ≤ G b := hG.2 b
  exact Function.monotone_iterate_of_id_le w759487 hij b

theorem w586498 {σ : Type} {e e' : ℕ} {P : MvPolynomial σ ℤ} (h : e ≤ e') (hP : v992012 e P) :
    v992012 e' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

end w071344

open w071344 in
theorem w973803 : w001057 := by
  intro G hG w727006 g σ ν F _ _ _ _ _ S X c' x' c x hS w217862 w578199
  let E : w198150 := ⟨X.K, S.U ⊕ S.T, S.v456095 c' (x' ∘ .inl), hS.indep⟩
  have w887369 : E.w889322 (G g) (x' ∘ .inl) := by
    refine ⟨?_, ?_, fun l => hS.size.2.1 (.inl l)⟩
    · have := hS.card_le
      change card (S.U ⊕ S.T) ≤ G g
      omega
    · have h1 : card σ ≤ card (σ ⊕ ν) := by rw [Fintype.card_sum]; omega
      have := hS.card_le
      omega
  obtain ⟨H, w152520, w954584, w708344⟩ := w727006.2.2.1 E (G g) σ (x' ∘ .inl) w887369 w578199
  refine ⟨H, w152520, w586498 (w496146 hG (by norm_num : 2 ≤ 10) g) w954584, ?_⟩
  have h' : aeval (Sum.elim c' x') (rename (Sum.inr ∘ Sum.inl : σ → S.γ ⊕ (σ ⊕ ν)) H) = 0 := by
    rw [aeval_rename]
    exact w708344
  have := w217862 _ h'
  rw [aeval_rename] at this
  exact this

end w439130.v262029.w374723.Field.v155653
