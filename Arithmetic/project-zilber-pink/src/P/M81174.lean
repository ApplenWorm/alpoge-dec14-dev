module
public import P.M46888

@[expose] public section

namespace w439130.w000119.v692232

namespace w335370

theorem w013486 (q : ℕ) : q + 1 ≤ 2 ^ q := Nat.lt_two_pow_self

end w335370

theorem w500101 : w335370 := by
  intro q
  have h := w335370.w013486 q
  unfold w030278 w521774
  constructor
  · calc 8 * (q + 1) * 2 = 16 * (q + 1) := by ring
      _ ≤ 16 * 2 ^ q := Nat.mul_le_mul_left 16 h
      _ = 2 ^ (q + 4) := by ring
  · calc 8 * (q + 1) * 2 * 2 ^ 2 * 2 ^ ((q + 4 + 1) * 2) = (q + 1) * 2 ^ (2 * q + 16) := by ring
      _ ≤ 2 ^ q * 2 ^ (2 * q + 16) := Nat.mul_le_mul_right _ h
      _ = 2 ^ (3 * q + 16) := by ring

end w439130.w000119.v692232
