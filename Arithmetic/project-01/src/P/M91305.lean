import P.M73618
import P.M26213

namespace w439130.v298554
open E v896959 E.w980052

def w641564 : Prop := ∀ d t : ℕ, 1 ≤ v022429 d t ∧ v022429 d t ≤ 2 ^ (v896959.w900349 E.v692232.v356608 d t + 8) ∧ 1 ≤ size d t ∧ size d t ≤ 2 ^ 2 ^ (8 * v022429 d t)

theorem w180281 {y c a b j : ℕ} (ha : w098372 0 y c a) (hb : b ≤ 2 ^ j) : w098372 0 (y + j) c (a ^ b) := by
  have ha' : a ≤ 2 ^ 2 ^ (y + c) := ha
  change a ^ b ≤ 2 ^ 2 ^ (y + j + c)
  refine (Nat.pow_le_pow_left ha' b).trans ?_
  rw [← pow_mul, add_right_comm, pow_add 2 (y + c)]
  exact Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_left _ hb)

theorem w624051 (l : ℕ) : l ≤ v692232.w053105 l + 1 ∧ v692232.w053105 l + 1 ≤ 2 ^ (l + 7) := by
  have e : v692232.w053105 l + 1 = 2 ^ (2 * ((l + 6 + 1) / 2)) := by
    rw [v692232.w053105, v692232.w734432, v692232.w932599, pow_mul, Nat.sub_add_cancel (Nat.one_le_pow _ _ (by norm_num)),
      show 4 = 2 ^ 2 from rfl]
  rw [e]
  exact ⟨Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right two_pos (by omega)), Nat.pow_le_pow_right two_pos (by omega)⟩

theorem w773266 {d r : ℕ} (hr : 1 ≤ r) (hd : d ≤ r) : (17 + 3 * r ^ 2) * d ≤ 2 ^ (100 * r + 8) := by
  have h₁ : 1 ≤ r ^ 2 := Nat.one_le_pow _ _ hr
  calc (17 + 3 * r ^ 2) * d ≤ 2 ^ 5 * r ^ 2 * r := Nat.mul_le_mul (by omega) hd
    _ = 2 ^ 5 * r ^ 3 := by ring
    _ ≤ 2 ^ 5 * (2 ^ r) ^ 3 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left Nat.lt_two_pow_self.le 3)
    _ = 2 ^ (5 + r * 3) := by rw [← pow_mul, ← pow_add]
    _ ≤ 2 ^ (100 * r + 8) := Nat.pow_le_pow_right two_pos (by omega)

theorem w912530 {d r l S : ℕ} (hl : 20 ≤ l) (hr : r ≤ l) (hd : d ≤ l) (hS : v692232.w053105 l + 1 = S) :
    w098372 0 (S + 2 * S) 40 (w500368 d r v692232.v356608 l (v692232.w053105 l) (v692232.w807173 l)) := by
  have w604852 : l ≤ S := hS ▸ (w624051 l).1
  have small : ∀ {y a : ℕ}, a ≤ y → w098372 0 y 0 a := fun h => w397003 (h.trans Nat.lt_two_pow_self.le)
  have n₀ := @w049637 0 S (by omega)
  have n := @w049637 0 (S + 2 * S) (by omega)
  have N := ((n₀ 2).mul (((n₀ 8).mul ((small hS.le).pow 2)).mul
    ((small w604852).add (n₀ (v692232.w929975 + 2) (by decide))))).add (n₀ 1)
  have κ : w098372 0 (S + 2 * S) 20 (v692232.w807173 l + 1) :=
    ((w180281 N (Nat.pow_le_pow_right two_pos (show 2 * v692232.w053105 l ≤ 2 * S by omega))).v558824
      (w773648 _ _)).mono (by decide)
  have P : w098372 0 (S + 2 * S) 2 ((8 * d) ^ (d + 1)) :=
    w180281 ((n₀ 8).mul (small (hd.trans w604852)))
      ((show d + 1 ≤ 2 * S by omega).trans Nat.lt_two_pow_self.le)
  have D : w098372 0 (S + 2 * S) 0 d := small (by omega)
  have R : w098372 0 (S + 2 * S) 0 r := small (by omega)
  have L : w098372 0 (S + 2 * S) 0 l := small (by omega)
  have M : w098372 0 (S + 2 * S) 0 (v692232.w053105 l + 1) := small (by omega)
  exact ((((n 100).mul D).mul (R.pow 4)).mul ((((n 8).mul (M.pow 2)).mul ((L.add (n v692232.v356608 (by decide))).add (n 1))).add
    (P.mul κ))).mono (by decide)

theorem w562147 (k : ℕ) : 0 < w949398 k :=
  Nat.mul_pos (by positivity) (Nat.add_pos_right _ (Nat.mul_pos (by norm_num) (Nat.pow_pos k.succ_pos)))

theorem w013159 : w641564 := by
  intro d t
  have e : w900349 v692232.v356608 d t = 100 * w807948 d t := by rw [w900349, w807948, v692232.w368983]; ring
  have h1 := w619629 d t
  have h2 := w458562 d t
  rw [v022429, size, w882494]
  generalize w900349 v692232.v356608 d t = l at e ⊢
  generalize w807948 d t = r at e h1 h2 ⊢
  obtain ⟨m₁, m₂⟩ := w624051 l
  have K := w912530 (d := d) (r := r) (l := l) (by omega) (by omega) (by omega) rfl
  have O : _ ≤ 2 ^ 2 ^ (_ + _) := (w393331 (by omega) K.w340776).mono (c' := 100) (by decide)
  exact ⟨le_max_of_le_right (by omega), max_le (e ▸ w773266 (by omega) (by omega))
    (m₂.trans (Nat.pow_le_pow_right two_pos (by omega))), w562147 _,
    O.trans (Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos (by omega)))⟩

end w439130.v298554
