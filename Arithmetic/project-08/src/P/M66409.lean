import P.M39275

namespace w439130.v850939.w270966

open w387988

def w598257 (d D : ℕ) : ℕ := 2 ^ 2 ^ (252500 * 2 ^ d + 8) * (2 + Nat.log 2 D) ^ 120

theorem w029431 {T K c d A L : ℕ} (hT : T ≤ A) (hK : K ≤ A) (hc : c ≤ A) (hd : 120 * d + 1 ≤ A)
    (hA : 202 ≤ A) (hL : 1 ≤ L) :
    T + 120 * d + 1 + K + c * (2 * (d + 100 * A * L)) ^ 120 ≤ A ^ 256 * L ^ 120 := by
  have w748681 : A ≤ A * L := Nat.le_mul_of_pos_right _ hL
  have h1 : 2 * (d + 100 * A * L) ≤ A ^ 2 * L := by
    have : 202 * (A * L) ≤ A * (A * L) := Nat.mul_le_mul_right _ hA
    calc 2 * (d + 100 * A * L) = 2 * d + 200 * (A * L) := by ring
      _ ≤ A * (A * L) := by omega
      _ = A ^ 2 * L := by ring
  have h2 : c * (2 * (d + 100 * A * L)) ^ 120 ≤ A ^ 241 * L ^ 120 :=
    calc _ ≤ A * (A ^ 2 * L) ^ 120 := Nat.mul_le_mul hc (Nat.pow_le_pow_left h1 _)
      _ = A ^ 241 * L ^ 120 := by ring
  have h3 : A ≤ A ^ 241 * L ^ 120 :=
    (Nat.le_self_pow (by norm_num) A).trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos hL))
  have h4 : 4 * (A ^ 241 * L ^ 120) ≤ A ^ 15 * (A ^ 241 * L ^ 120) :=
    Nat.mul_le_mul_right _ (le_trans (by omega) (Nat.le_self_pow (by norm_num) A))
  calc _ ≤ 4 * (A ^ 241 * L ^ 120) := by omega
    _ ≤ A ^ 15 * (A ^ 241 * L ^ 120) := h4
    _ = A ^ 256 * L ^ 120 := by ring

def w159316 (k : ℕ) : ℕ := 2 ^ 2 ^ k

theorem w658298 {m n : ℕ} (h : m ≤ n) : w159316 m ≤ w159316 n :=
  Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos h)

theorem w967756 : w854032 = w159316 2170 := rfl

theorem w093230 {c d D E : ℕ} (hK : (c * 2 ^ 120 * (42 * 120) ^ (21 * 120)) ^ 2 ≤ w159316 17)
    (hc : c ≤ w159316 17) (hE : 2170 ≤ E) (hd : 120 * d + 1 ≤ E) :
    w266255 c 120 d (w159316 E) D ≤ w159316 (E + 8) * (2 + Nat.log 2 D) ^ 120 := by
  have w299581 := w658298 (show 17 ≤ E by omega)
  have w004449 : E ≤ w159316 E := (Nat.lt_two_pow_self (n := E)).le.trans Nat.lt_two_pow_self.le
  have w376869 : w159316 (E + 8) = w159316 E ^ 256 := by
    unfold w159316
    rw [pow_add 2 E 8, pow_mul]
    norm_num
  rw [w376869]
  exact w029431 (w967756.le.trans (w658298 hE)) (hK.trans w299581) (hc.trans w299581)
    (hd.trans w004449) (le_trans (le_trans (by norm_num) hE) w004449) (le_trans one_le_two (Nat.le_add_right _ _))

theorem w015361 (d D : ℕ) : bound d D ≤ w598257 d D := by
  have hd : d < 2 ^ d := Nat.lt_two_pow_self
  have hA : w387805 d 99 = w159316 (252500 * 2 ^ d) :=
    congrArg w159316 (by ring : 2500 * 2 ^ d * (99 + 2) = 252500 * 2 ^ d)
  unfold bound
  rw [hA]
  exact w093230 (by decide +kernel) (by decide +kernel) (by omega) (by omega)

theorem w257527 : w716228 w598257 := fun F _ _ W p hΔ w624850 hp hB hD =>
  w903491 F W p hΔ w624850 hp ((w015361 _ _).trans_lt hB) hD

end w439130.v850939.w270966
