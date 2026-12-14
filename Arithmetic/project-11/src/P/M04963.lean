import P.M12451
import P.M06764
import P.M70725
import P.M64022
import P.M78569

namespace w439130.w873140
open w286904

def w426294 (d t : ℕ) : ℕ := (17 + 3 * v896959.w807948 d t ^ 2) * d
def w929288 (d t : ℕ) : ℕ := w403962.w693281.w713114 (w882494 4 w671148 w995894 d t)
def w253516 (B : ℕ → ℕ → ℕ → ℕ → ℕ) (d t : ℕ) : ℕ :=
  B (w426294 d t) (d + 1) (w671148 (v896959.w900349 4 d t) + 1) (w929288 d t)
def w289005 (B : ℕ → ℕ → ℕ → ℕ → ℕ) (d t : ℕ) : ℕ :=
  v896959.w466947 w403962.w525494.w316249 d t (w253516 B d t) ((w253516 B d t + 1) * w929288 d t)

def w349787 : Prop := ∀ d t : ℕ, w289005 (w761092 w257939) d t ≤ w351061.w719260 2 (2500 * 2 ^ d * (t + 2))

theorem w262421 (hc : w616844 4 w671148 w995894) {B : ℕ → ℕ → ℕ → ℕ → ℕ} (hB : w564828.w877623 v285448 B)
    (d t : ℕ) : w351061.w588642 d (1 / (t + 1)) (w289005 B d t) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · exact w622566 _ _
  refine v896959.v569708 w403962.w525494.w316249 w403962.w525494.w834118 w403962.w278415.w835963 4 _ _ d t _ _ hd (hc (v896959.w900349 4 d t)) ?_
  obtain ⟨h1, h2, h3, h4⟩ := w875755 4 (v896959.w900349 4 d t) (w671148 (v896959.w900349 4 d t)) (w995894 (v896959.w900349 4 d t)) hd (w619629 d t)
  have hcard : Fintype.card (v896959.v574918 (v896959.w807948 d t)) = 17 + 3 * v896959.w807948 d t ^ 2 := by simp; ring
  have hmul : ∀ c : ℕ, c ≤ 17 → c * d ≤ w426294 d t := fun c hc =>
    Nat.mul_le_mul_right d (le_trans hc (Nat.le_add_right 17 _))
  have one : 1 ≤ w426294 d t := le_trans (by omega) (hmul 1 (by norm_num))
  unfold w253516 w929288 w882494
  generalize v896959.w500368 d (v896959.w807948 d t) 4 (v896959.w900349 4 d t) (w671148 (v896959.w900349 4 d t)) (w995894 (v896959.w900349 4 d t)) = k at h1 h2 h3 h4 ⊢
  have hs := w403962.w693281.w631426.1 k
  have w058584 : k ≤ w403962.w693281.w713114 k := le_trans (by nlinarith) hs
  have hle : w426294 d t ≤ w403962.w693281.w713114 k := by
    unfold w426294
    rw [← hcard]
    calc Fintype.card (v896959.v574918 (v896959.w807948 d t)) * d ≤ k * k := Nat.mul_le_mul h1 (by omega)
      _ = k ^ 2 := (sq k).symm
      _ ≤ w403962.w693281.w713114 k := hs
  exact w403962.w693281.w631426.2 d _ _ _ _ k _ _ h1 (by rw [Fintype.card_fin]; exact h2) (by omega) (Nat.succ_pos _) h4 h3
    (hB _ _ _ _ _ (w426294 d t) (w403962.w693281.w713114 k)
      (by rw [Fintype.card_prod, Fintype.card_fin, hcard]; exact le_rfl)
      (by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]; exact hmul 7 (by norm_num))
      (by rw [Fintype.card_unit]; exact one) one hle (Nat.succ_pos _) (h4.trans w058584) (h3.trans w058584))

end w439130.w873140
