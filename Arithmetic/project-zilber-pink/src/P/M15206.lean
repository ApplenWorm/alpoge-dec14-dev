import Mathlib

set_option autoImplicit false
namespace w399838.w814828

variable {R m j a c : ℕ} (b : 65536 ≤ R)
include b
theorem w069397 : 65536 * R ≤ R * R ∧ 65536 * (R * R) ≤ R ^ 3 :=
  ⟨Nat.mul_le_mul_right _ b, (Nat.mul_le_mul_right _ b).trans_eq (by ring)⟩
theorem w098041 (u : a ≤ R + 1) (v : c ≤ R + 1) : a ^ c ≤ 2 ^ R ^ 3 :=
  (Nat.pow_le_pow_left (u.trans R.lt_two_pow_self) c).trans ((pow_mul _ _ _).ge.trans (Nat.pow_le_pow_right two_pos
    ((Nat.mul_le_mul_left R v).trans (by have := w069397 b; rw [mul_add_one]; omega))))
theorem v952775 (h : m ≤ 2 ^ R ^ 3) (e : j ≤ R ^ 3) : (2 * m + 3) ^ j ≤ 2 ^ R ^ 7 := by
  have := w069397 b
  refine (Nat.pow_le_pow_left (show _ ≤ 2 ^ (R ^ 3 + 3) by have := Nat.one_le_two_pow (n := R ^ 3); rw [pow_add]; omega) j).trans
    ((pow_mul _ _ _).ge.trans (Nat.pow_le_pow_right two_pos ?_))
  rw [show R ^ 7 = R * R ^ 3 * R ^ 3 by ring]
  exact Nat.mul_le_mul (le_trans (by omega) (Nat.mul_le_mul_right _ b)) e
theorem w039484 : R + 1 ≤ 2 ^ R ^ 3 ∧ 2 ^ R ^ 3 ≤ 2 ^ R ^ 7 ∧ 4 * 2 ^ R ^ 7 ≤ 2 ^ 2 ^ (R + 5) := by
  refine ⟨by simpa using w098041 b le_rfl (show 1 ≤ R + 1 by omega), Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right (by omega) (by omega)),
    (pow_add 2 2 _).ge.trans (Nat.pow_le_pow_right two_pos ?_)⟩
  obtain ⟨q, h1, h2⟩ : ∃ q, 16 * q ≤ R ∧ R < 16 * (q + 1) := ⟨R / 16, by omega, by omega⟩
  have h3 : R ≤ 2 ^ (q + 4) := by have := q.lt_two_pow_self; rw [pow_add]; omega
  have h4 := (Nat.pow_le_pow_left h3 7).trans ((pow_mul _ _ _).ge.trans (Nat.pow_le_pow_right two_pos (show _ ≤ R by omega)))
  have := Nat.one_le_two_pow (n := R)
  rw [pow_add]
  omega
omit b in
theorem w263080 (a : ℕ) : 2 * a ≤ 2 ^ 2 ^ (a + 5) := by
  have := a.lt_two_pow_self
  have := (2 ^ (a + 5)).lt_two_pow_self
  have := pow_add 2 a 5
  omega

end w399838.w814828
