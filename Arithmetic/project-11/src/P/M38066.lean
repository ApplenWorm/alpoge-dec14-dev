import P.M12451

namespace w403962.w180618
open w439130
open w873140

structure w098372 (X e a : ℕ) : Prop where
  le : a ≤ X ^ e

namespace w098372
variable {X e e' a b : ℕ}

theorem mono (hX : 2 ≤ X) (h : w098372 X e a) (he : e ≤ e') : w098372 X e' a :=
  ⟨h.le.trans (Nat.pow_le_pow_right (by omega) he)⟩
theorem v558824 (h : w098372 X e a) (hb : b ≤ a) : w098372 X e b := ⟨hb.trans h.le⟩
theorem mul (h : w098372 X e a) (h' : w098372 X e' b) : w098372 X (e + e') (a * b) :=
  ⟨(Nat.mul_le_mul h.le h'.le).trans_eq (pow_add _ _ _).symm⟩
theorem pow (h : w098372 X e a) (b : ℕ) : w098372 X (e * b) (a ^ b) :=
  ⟨(Nat.pow_le_pow_left h.le b).trans_eq (pow_mul _ _ _).symm⟩
theorem add (hX : 2 ≤ X) (h : w098372 X e a) (h' : w098372 X e b) : w098372 X (e + 1) (a + b) :=
  ⟨(Nat.add_le_add h.le h'.le).trans (by rw [pow_succ, ← mul_two]; exact Nat.mul_le_mul_left _ hX)⟩
theorem v639272 (hX : 2 ≤ X) (h : w098372 X e a) : w098372 X (e + 1) (a + 1) :=
  h.add hX ⟨Nat.one_le_pow _ _ (by omega)⟩
theorem const (hX : 30 ≤ X) (e : ℕ) (h : a ≤ 30 ^ e) : w098372 X e a :=
  ⟨h.trans (Nat.pow_le_pow_left hX e)⟩
end w098372

variable {X d : ℕ}

theorem w593280 (hd : 1 ≤ d) (hX : 30 * d ≤ X) :
    w098372 X 22 (2 ^ w879222 (50 * d * 2) ^ 2) := by
  have w687945 : 30 ≤ X := by omega
  have h₁ : w879222 (50 * d * 2) ^ 2 ≤ Nat.log 2 (6 * (50 * d * 2)) * 8 + 26 := by
    unfold w879222
    have h := Nat.sqrt_le' (Nat.log 2 (6 * (50 * d * 2)) + 1)
    generalize Nat.sqrt (Nat.log 2 (6 * (50 * d * 2)) + 1) = s at h ⊢
    generalize Nat.log 2 (6 * (50 * d * 2)) = l at h ⊢
    zify at h ⊢
    nlinarith [sq_nonneg (2 * (s : ℤ) - 3)]
  have h₂ : w098372 X 2 (2 ^ Nat.log 2 (6 * (50 * d * 2))) :=
    ⟨(Nat.pow_log_le_self 2 (by omega)).trans (by nlinarith)⟩
  refine ((h₂.pow 8).mul (w098372.const (a := 2 ^ 26) w687945 6 (by norm_num))).v558824 ?_
  rw [← pow_mul, ← pow_add]
  exact Nat.pow_le_pow_right two_pos h₁

theorem w682212 (hd : 1 ≤ d) (hX : 30 * d ≤ X) {E : ℕ} (hE : w098372 X 4608 E) :
    w098372 X (1860000 * d) (w885786 (50 * d) 2 E) := by
  have w687945 : 30 ≤ X := by omega
  have hc := w593280 hd hX
  have hc' : w098372 X 22 (w879222 (50 * d * 2) ^ 2) := hc.v558824 Nat.lt_two_pow_self.le
  have hb : w098372 X 2 (50 * d * 2) := ⟨by nlinarith⟩
  have hl : Nat.log 2 2 = 1 := Nat.log_eq_one_iff'.2 ⟨le_rfl, by norm_num⟩
  unfold w885786
  rw [hl, mul_comm (50 * d * (1 + 2) * 2 ^ 2), pow_mul 2]
  refine (((w098372.const (a := 4) w687945 1 (by norm_num)).mul (hc.pow _)).mul
    (((((w098372.const (a := 128 * 2 ^ 3) w687945 3 (by norm_num)).mul hc').mul (hb.pow 4)).mul
        (hE.pow 4)).pow _)).mono
    (by omega) ?_
  omega

end w403962.w180618
