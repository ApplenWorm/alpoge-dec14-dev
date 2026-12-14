module
public import P.M87273

@[expose] public section

namespace w439130.V.w121505.v126221

namespace w850638

private theorem w164854 {a A : ℕ} (hA : w353121 a 3 ≤ A) : 2 * w353121 a 1 + 3 ≤ A := by
  have hc : 1000 ≤ w353121 a 1 := by simp only [w353121, pow_one]; omega
  have h3 : w353121 a 3 = w353121 a 1 * w353121 a 1 * w353121 a 1 := by simp only [w353121]; ring
  rw [h3] at hA
  have h4 : 3 * w353121 a 1 ≤ w353121 a 1 * w353121 a 1 := Nat.mul_le_mul_right _ (by omega)
  have h5 : w353121 a 1 * w353121 a 1 ≤ w353121 a 1 * w353121 a 1 * w353121 a 1 := Nat.le_mul_of_pos_right _ (by omega)
  omega

private theorem w332214 (a A L i : ℕ) :
    A * (v538031 a A L (i + 1) + w353121 a 1) = A * (A * (v538031 a A L i + w353121 a 1)) + A * (w353121 a 1 + 2) := by
  simp only [v538031]
  ring

private theorem bound {a A L : ℕ} (hA : 2 * w353121 a 1 + 3 ≤ A) (hL : 0 < L) (i : ℕ) :
    A * (v538031 a A L i + w353121 a 1) + A * (w353121 a 1 + 2) ≤ A ^ (2 * i + 2) * L := by
  induction i with
  | zero =>
    simp only [v538031, Nat.mul_zero, Nat.zero_add, pow_two]
    rw [← Nat.mul_add, Nat.mul_assoc]
    apply Nat.mul_le_mul_left
    have : (2 * w353121 a 1 + 3) * L ≤ A * L := Nat.mul_le_mul_right L hA
    nlinarith
  | succ i ih =>
    rw [w332214]
    have hA2 : 2 ≤ A := by omega
    set z := A * (v538031 a A L i + w353121 a 1)
    set B := A * (w353121 a 1 + 2)
    have h1 : A * z + B + B ≤ A * (z + B) := by nlinarith
    have h2 : A * (z + B) ≤ A * (A ^ (2 * i + 2) * L) := Nat.mul_le_mul_left A ih
    have h3 : A * (A ^ (2 * i + 2) * L) ≤ A ^ (2 * (i + 1) + 2) * L := by
      have e : A ^ (2 * (i + 1) + 2) * L = A * A * (A ^ (2 * i + 2) * L) := by ring
      rw [e, Nat.mul_assoc]
      exact Nat.le_mul_of_pos_left _ (by omega)
    omega

end w850638

theorem w330738 : w850638 := by
  intro a A L n hA hL hn
  have hA' := w850638.w164854 hA
  have hb := w850638.bound hA' hL n
  have hc : n + 1 ≤ w353121 a 1 := by
    simp only [w353121, pow_one]
    omega
  have : w353121 a 1 + 2 ≤ A * (w353121 a 1 + 2) := Nat.le_mul_of_pos_left _ (by omega)
  omega

end w439130.V.w121505.v126221
