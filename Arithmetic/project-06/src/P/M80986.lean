import P.M48751
import P.M51621

namespace w439130.V.w121505.w295280
open w351061 (w719260)

theorem w890159 (h k x : ℕ) : w719260 (h + k) x = w719260 h (w719260 k x) := by
  induction h with
  | zero => simp [w351061.w719260]
  | succ h ih => rw [Nat.add_right_comm, w351061.w719260, ih, w351061.w719260]

theorem w834081 (h : ℕ) : Monotone (w719260 h) := by
  induction h with
  | zero => exact fun _ _ hab => hab
  | succ h ih => exact fun _ _ hab => Nat.pow_le_pow_right (by norm_num) (ih hab)

theorem w742445 (h x : ℕ) : x ≤ w719260 h x := by
  induction h with
  | zero => exact le_rfl
  | succ h ih => exact ih.trans Nat.lt_two_pow_self.le

def w001898 (g : ℕ) : ℕ := g + 1 + w353121 (g + 1) 1 + w353121 (g + 1) 2

theorem w988879 {g d : ℕ} (hd : d ≤ g) :
    10 ^ 4 * (g + d + 1) ^ 3 + 4 * (w001898 g + 1) ≤ 10 ^ 8 * (g + 1) ^ 3 := by
  have h1 : (g + d + 1) ^ 3 ≤ 8 * (g + 1) ^ 3 := by
    calc (g + d + 1) ^ 3 ≤ (2 * (g + 1)) ^ 3 := Nat.pow_le_pow_left (by omega) 3
      _ = 8 * (g + 1) ^ 3 := by ring
  have h2 : 1 ≤ g + 1 := by omega
  have w911673 : (g + 1) ^ 2 ≤ (g + 1) ^ 3 := Nat.pow_le_pow_right h2 (by norm_num)
  have h7 : g + 1 ≤ (g + 1) ^ 3 := Nat.le_self_pow (by norm_num) _
  have h3 : (g + 2) ^ 2 ≤ 4 * (g + 1) ^ 3 := by nlinarith
  have h4 : g + 2 ≤ 2 * (g + 1) ^ 3 := by linarith
  have h5 : 1 ≤ (g + 1) ^ 3 := Nat.one_le_pow _ _ h2
  simp only [w001898, w353121, pow_one]
  nlinarith

theorem w329221 {g d : ℕ} (hd : d ≤ g) : w160121 (g + d) (2 ^ w001898 g) ≤ w642877 g := by
  have he := w988879 hd
  unfold w160121 w642877
  rw [show (5 : ℕ) = 4 + 1 from rfl, w890159]
  refine w834081 4 ?_
  have hb : (2 ^ w001898 g + 1) ^ 4 ≤ 2 ^ (4 * (w001898 g + 1)) := by
    rw [pow_mul']
    exact Nat.pow_le_pow_left (by rw [pow_succ]; have := Nat.one_le_two_pow (n := w001898 g); omega) 4
  calc 2 ^ (10 ^ 4 * (g + d + 1) ^ 3) * (2 ^ w001898 g + 1)
      ≤ 2 ^ (10 ^ 4 * (g + d + 1) ^ 3) * 2 ^ (4 * (w001898 g + 1)) :=
        Nat.mul_le_mul_left _ ((Nat.le_self_pow (by norm_num) _).trans hb)
    _ = 2 ^ (10 ^ 4 * (g + d + 1) ^ 3 + 4 * (w001898 g + 1)) := (pow_add _ _ _).symm
    _ ≤ 2 ^ (10 ^ 8 * (g + 1) ^ 3) := Nat.pow_le_pow_right (by norm_num) he
    _ = w719260 1 (10 ^ 8 * (g + 1) ^ 3) := rfl

theorem w463064 (g : ℕ) : size (w001898 g) ≤ w642877 g := by
  have he := w988879 (le_refl g)
  unfold w642877
  rw [show (5 : ℕ) = 2 + 3 from rfl, w890159]
  refine w834081 2 ?_
  exact (show w001898 g ≤ 10 ^ 8 * (g + 1) ^ 3 by omega).trans (w742445 3 _)

theorem w719243 (g : ℕ) : g < size (w001898 g) :=
  (show g < w001898 g by unfold w001898; omega).trans_le (v986156 _)

end w439130.V.w121505.w295280
