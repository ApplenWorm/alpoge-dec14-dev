module

public import P.M29757

@[expose] public section

namespace w387988

open w351061

private theorem w251363 (w947525 : w443720) (w491845 : w418395)
    {n : ℕ} (h0 : w958142 n) (h1 : w958142 (n + 1)) (h2 : w958142 (n + 2)) :
    w856042 (1 * (n * (n + 2)) * (n + 1) ^ 2) ^ 2 ≤ (n + 1) ^ 3 := by
  obtain ⟨hmul, w462571, -, -⟩ := w947525
  have w062432 : w856042 (1 * (n * (n + 2)) * (n + 1) ^ 2) ≤ w856042 n * w856042 (n + 2) * w856042 (n + 1) := by
    rw [one_mul]
    calc w856042 (n * (n + 2) * (n + 1) ^ 2) ≤ w856042 (n * (n + 2)) * w856042 ((n + 1) ^ 2) := hmul _ _
      _ ≤ w856042 n * w856042 (n + 2) * w856042 (n + 1) := by
        rw [w462571 _ _ two_pos]
        exact Nat.mul_le_mul_right _ (hmul _ _)
  calc w856042 (1 * (n * (n + 2)) * (n + 1) ^ 2) ^ 2
      ≤ (w856042 n * w856042 (n + 2) * w856042 (n + 1)) ^ 2 := Nat.pow_le_pow_left w062432 2
    _ = w856042 n ^ 2 * w856042 (n + 2) ^ 2 * w856042 (n + 1) ^ 2 := by ring
    _ ≤ n * (n + 2) * (n + 1) :=
      Nat.mul_le_mul (Nat.mul_le_mul (w491845 2 n h0) (w491845 2 _ h2)) (w491845 2 _ h1)
    _ ≤ (n + 1) ^ 3 := by nlinarith

theorem w884719 : w807307 := by
  intro w947525 w491845 K habc n h0 h1 h2
  have hR := w251363 w947525 w491845 h0 h1 h2
  have w157207 := habc 1 (n * (n + 2)) ((n + 1) ^ 2) one_pos (Nat.mul_pos h0.1 (by omega))
    (Nat.coprime_one_left _) (by ring)
  have w036682 : ((n : ℝ) + 1) ^ 2 ≤
      K * (w856042 (1 * (n * (n + 2)) * (n + 1) ^ 2) : ℝ) ^ (1 + 1 / 6 : ℝ) := by
    exact_mod_cast w157207
  have hcast : (w856042 (1 * (n * (n + 2)) * (n + 1) ^ 2) : ℝ) ^ 2 ≤ ((n : ℝ) + 1) ^ 3 := by
    exact_mod_cast hR
  set R := w856042 (1 * (n * (n + 2)) * (n + 1) ^ 2)
  set N : ℝ := (n : ℝ) + 1
  have hN : 0 < N := by positivity
  have w266954 : (R : ℝ) ^ (1 + 1 / 6 : ℝ) ≤ N ^ (7 / 4 : ℝ) := by
    calc (R : ℝ) ^ (1 + 1 / 6 : ℝ) = ((R : ℝ) ^ 2) ^ (7 / 12 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
          norm_num
      _ ≤ (N ^ 3) ^ (7 / 12 : ℝ) := Real.rpow_le_rpow (by positivity) hcast (by norm_num)
      _ = N ^ (7 / 4 : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hN.le]
          norm_num
  have hK : 0 ≤ K := by
    by_contra hK
    have := Real.rpow_nonneg (Nat.cast_nonneg R) (1 + 1 / 6 : ℝ)
    nlinarith
  have w767582 : N ^ (1 / 4 : ℝ) ≤ K := by
    refine le_of_mul_le_mul_right ?_ (Real.rpow_pos_of_pos hN (7 / 4 : ℝ))
    calc N ^ (1 / 4 : ℝ) * N ^ (7 / 4 : ℝ) = N ^ 2 := by
          rw [← Real.rpow_add hN]
          norm_num
      _ ≤ K * N ^ (7 / 4 : ℝ) := w036682.trans (mul_le_mul_of_nonneg_left w266954 hK)
  calc ((n + 1 : ℕ) : ℝ) = (N ^ (1 / 4 : ℝ)) ^ 4 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hN.le]
        norm_num [N]
    _ ≤ K ^ 4 := pow_le_pow_left₀ (Real.rpow_nonneg hN.le _) w767582 4

end w387988
