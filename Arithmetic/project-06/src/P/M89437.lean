module
public import P.M04836

@[expose] public section

noncomputable section
namespace w439130.v262029.w374723.Field.v155653
open MvPolynomial w439130.V w439130.V.w618655 w439130.V.w618655.Field

namespace w871561

theorem w424165 {G : ℕ → ℕ} (hG : w767388 G) (b : ℕ) : b ≤ G b := by
  have h : b + 2 ≤ (b + 2) ^ (b + 2) := Nat.le_self_pow (by omega) _
  have := hG.2 b
  omega

theorem w496146 {G : ℕ → ℕ} (hG : w767388 G) {i j : ℕ} (hij : i ≤ j) (b : ℕ) : G^[i] b ≤ G^[j] b := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [add_comm, Function.iterate_add_apply]
  exact Function.id_le_iterate_of_id_le (fun a => w424165 hG a) k _

theorem w586498 {a b : ℕ} (hab : a ≤ b) {ι : Type} {P : MvPolynomial ι ℤ} (h : v992012 a P) : v992012 b P :=
  ⟨h.1.trans hab, h.2.trans (Nat.pow_le_pow_right (by norm_num) hab)⟩

theorem w211533 {a b : ℕ} (hab : a ≤ b) {ι R : Type} [CommRing R] {t : ι → R} (h : w536890 a t) :
    w536890 b t := by
  obtain ⟨H, hH, hb, he⟩ := h
  exact ⟨H, hH, w586498 hab hb, he⟩

end w871561

open w871561 in
theorem w541138 : w249744 := by
  intro G hG w727006 w652661 g σ ν _ _ _ _ S X c' x' 𝒢 hS w614938 F _ c x hspec
  let E : w198150 := { K := X.K, τ := S.U ⊕ S.T, y := S.v456095 c' (x' ∘ .inl), indep := hS.indep }
  have w687945 : G g ≤ G^[30] g := w496146 hG (i := 1) (by norm_num) g
  have hcard := hS.card_le
  have w977455 : E.w889322 (G^[30] g) (Sum.elim c' x') := by
    refine ⟨?_, ?_, ?_⟩
    · change Fintype.card (S.U ⊕ S.T) ≤ _
      omega
    · rw [Fintype.card_sum]
      omega
    · rintro (j | l)
      · exact w211533 w687945 (hS.size.1 j)
      · exact w211533 w687945 (hS.size.2.1 l)
  obtain ⟨h, hb, w713276, w167635⟩ := w652661 E (G^[30] g) _ (Sum.elim c' x') 𝒢 w977455 hS.top w614938
  by_cases hz : aeval (Sum.elim c x) h = 0
  · left
    let T : S.U ⊕ S.T → S.γ ⊕ (σ ⊕ ν) := Sum.elim (fun j => .inl j.1) fun i => .inr (.inl i.1)
    have hT : Sum.elim c' x' ∘ T = E.y := by
      funext k
      rcases k with j | i <;> rfl
    have halg : ∀ l, w854558 (G (G^[30] g)) E.y (Sum.elim c' x' l) := fun l =>
      w211533 (w424165 hG _) (w977455.2.2 l)
    obtain ⟨H, w152520, w954584, w216419⟩ :=
      w727006.2.2.2.2.2.2.2.2.1 E (G (G^[30] g)) _ (Sum.elim c' x') T h hT halg hb w713276
    have h32 : G (G (G^[30] g)) ≤ G^[60] g := by
      have e : G (G (G^[30] g)) = G^[2 + 30] g := by rw [Function.iterate_add_apply]; rfl
      rw [e]
      exact w496146 hG (by norm_num) g
    refine ⟨H, w152520, w586498 h32 w954584, ?_⟩
    have w573381 := w216419 F (Sum.elim c x) hspec hz
    convert w573381 using 3
    funext k
    rcases k with j | i <;> rfl
  · right
    obtain ⟨z, w893298, hzw⟩ := w167635 F (Sum.elim c x) hspec hz
    exact ⟨z, w893298, fun j => hzw (.inl j), fun l => hzw (.inr l)⟩

end w439130.v262029.w374723.Field.v155653
