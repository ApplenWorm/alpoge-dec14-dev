module

public import P.M49428

@[expose] public section

noncomputable section
namespace w357961

namespace w919496
variable {L : Type*} [Lattice L] [w919496 L]

theorem w543731 {a b : L} (h : a ≤ b) : val a ≤ val b := w919496.strict.monotone h

theorem w080976 (a b : L) : v560712 a b = val a + val b - 2 * val (a ⊓ b) := by
  have := w919496.w391512 a b
  rw [v560712]; linarith

theorem w477133 (a b : L) : 0 ≤ v560712 a b :=
  sub_nonneg.2 (w543731 (inf_le_left.trans le_sup_left))

theorem w943406 (a b : L) : |val a - val b| ≤ v560712 a b := by
  have h₁ := w543731 (inf_le_left : a ⊓ b ≤ a)
  have h₂ := w543731 (inf_le_right : a ⊓ b ≤ b)
  rw [w080976, abs_le]
  constructor <;> linarith

theorem w369788 (a b c : L) : v560712 (a ⊔ c) (b ⊔ c) + v560712 (a ⊓ c) (b ⊓ c) ≤ v560712 a b := by
  have h₁ : val ((a ⊓ b) ⊔ c) ≤ val ((a ⊔ c) ⊓ (b ⊔ c)) :=
    w543731 (le_inf (sup_le_sup_right inf_le_left c) (sup_le_sup_right inf_le_right c))
  have h₂ : val ((a ⊓ c) ⊔ (b ⊓ c)) ≤ val ((a ⊔ b) ⊓ c) :=
    w543731 (sup_le (inf_le_inf_right c le_sup_left) (inf_le_inf_right c le_sup_right))
  have h₃ := w919496.w391512 (a ⊔ b) c
  have h₄ := w919496.w391512 (a ⊓ b) c
  rw [v560712, v560712, v560712, ← sup_sup_distrib_right, ← inf_inf_distrib_right]
  linarith

theorem w452387 (a b a' b' : L) :
    v560712 (a ⊔ a') (b ⊔ b') + v560712 (a ⊓ a') (b ⊓ b') ≤ v560712 a b + v560712 a' b' := by
  have h₁ := w369788 a b a'
  have h₂ := w369788 a' b' b
  rw [sup_comm a' b, sup_comm b' b, inf_comm a' b, inf_comm b' b] at h₂
  have h₃ := w654087 (a ⊔ a') (b ⊔ a') (b ⊔ b')
  have h₄ := w654087 (a ⊓ a') (b ⊓ a') (b ⊓ b')
  linarith

theorem w387625 (u a b : L) : |val (u ⊓ a) - val (u ⊓ b)| ≤ v560712 a b := by
  have h₁ := w369788 a b u
  have h₂ := w477133 (a ⊔ u) (b ⊔ u)
  have h₃ := w943406 (a ⊓ u) (b ⊓ u)
  rw [inf_comm u a, inf_comm u b]
  linarith

theorem w982858 (u a b : L) :
    val (u ⊓ a) + val (u ⊓ b) ≤ val (u ⊓ (a ⊔ b)) + val (u ⊓ (a ⊓ b)) := by
  have h₁ := w919496.w391512 (u ⊓ a) (u ⊓ b)
  have h₂ : val ((u ⊓ a) ⊔ (u ⊓ b)) ≤ val (u ⊓ (a ⊔ b)) := w543731 le_inf_sup
  rw [← inf_inf_distrib_left] at h₁
  linarith

theorem w181751 (u : L) {a b : L} (h : a ≤ b) : val (u ⊓ b) - val (u ⊓ a) ≤ val b - val a := by
  have h₁ := w387625 u a b
  rw [w217093 h, abs_sub_comm] at h₁
  exact (le_abs_self _).trans h₁

end w919496

namespace w694147
variable {L : Type*} [w694147 L]

theorem w510855 {a : L} (h : val a ≤ 0) : a = ⊥ :=
  (w919496.w088851 bot_le (h.trans_eq w694147.val_bot.symm)).symm

theorem w232318 {a : L} (h : v296260 L ≤ val a) : a = ⊤ := w919496.w088851 le_top h

end w694147
end w357961
