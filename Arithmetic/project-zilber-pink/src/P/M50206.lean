module

public import P.M49428

@[expose] public section

noncomputable section
namespace w357961

namespace w919496
variable {L : Type*} [Lattice L] [w919496 L]

theorem w543731 {a b : L} (h : a ≤ b) : val a ≤ val b := w472769 h

theorem w080976 (a b : L) : v560712 a b = val a + val b - 2 * val (a ⊓ b) := by
  have := w391512 a b
  unfold v560712
  linarith

theorem w477133 (a b : L) : 0 ≤ v560712 a b := w678893 a b

theorem w943406 (a b : L) : |val a - val b| ≤ v560712 a b := w318761 a b

theorem w369788 (a b c : L) : v560712 (a ⊔ c) (b ⊔ c) + v560712 (a ⊓ c) (b ⊓ c) ≤ v560712 a b := by
  have e1 : (a ⊔ c) ⊔ (b ⊔ c) = (a ⊔ b) ⊔ c := (sup_sup_distrib_right a b c).symm
  have e2 : (a ⊓ c) ⊓ (b ⊓ c) = (a ⊓ b) ⊓ c := (inf_inf_distrib_right a b c).symm
  have m1 := w391512 (a ⊔ b) c
  have w066881 := w391512 (a ⊓ b) c
  have l1 := w472769 (le_inf (sup_le_sup_right inf_le_left c) (sup_le_sup_right inf_le_right c) :
    (a ⊓ b) ⊔ c ≤ (a ⊔ c) ⊓ (b ⊔ c))
  have w079641 := w472769 (sup_le (inf_le_inf_right c le_sup_left) (inf_le_inf_right c le_sup_right) :
    (a ⊓ c) ⊔ (b ⊓ c) ≤ (a ⊔ b) ⊓ c)
  unfold v560712
  rw [e1, e2]
  linarith

theorem w452387 (a b a' b' : L) :
    v560712 (a ⊔ a') (b ⊔ b') + v560712 (a ⊓ a') (b ⊓ b') ≤ v560712 a b + v560712 a' b' := by
  have h1 := w369788 a b a'
  have h2 := w369788 a' b' b
  rw [sup_comm a' b, sup_comm b' b, inf_comm a' b, inf_comm b' b] at h2
  have t1 := w654087 (a ⊔ a') (b ⊔ a') (b ⊔ b')
  have t2 := w654087 (a ⊓ a') (b ⊓ a') (b ⊓ b')
  linarith

theorem w387625 (u a b : L) : |val (u ⊓ a) - val (u ⊓ b)| ≤ v560712 a b := by
  rw [inf_comm u a, inf_comm u b]
  exact (w318761 _ _).trans (w899867 a b u)

theorem w982858 (u a b : L) :
    val (u ⊓ a) + val (u ⊓ b) ≤ val (u ⊓ (a ⊔ b)) + val (u ⊓ (a ⊓ b)) := by
  have h := w391512 (u ⊓ a) (u ⊓ b)
  rw [← inf_inf_distrib_left] at h
  have l := w472769 (sup_le (inf_le_inf_left u le_sup_left) (inf_le_inf_left u le_sup_right) :
    (u ⊓ a) ⊔ (u ⊓ b) ≤ u ⊓ (a ⊔ b))
  linarith

theorem w181751 (u : L) {a b : L} (h : a ≤ b) :
    val (u ⊓ b) - val (u ⊓ a) ≤ val b - val a := by
  have h1 := w391512 (u ⊓ b) a
  have h2 : u ⊓ b ⊓ a = u ⊓ a := by rw [inf_assoc, inf_eq_right.mpr h]
  have h3 := w472769 (sup_le inf_le_right h : u ⊓ b ⊔ a ≤ b)
  rw [h2] at h1
  linarith

end w919496

namespace w694147
variable {L : Type*} [w694147 L]

theorem w510855 {a : L} (h : val a ≤ 0) : a = ⊥ := w974805 h

theorem w232318 {a : L} (h : v296260 L ≤ val a) : a = ⊤ := w614521 h

end w694147
end w357961
