module
public import P.M46566

@[expose] public section

namespace w439130.w409989.w451509

open w351061 w387988

namespace w316034

theorem w942496 {m N : ℕ} (hm : 0 < m) (hN : N ≠ 0) : w856042 (m ^ N) ≤ m := by
  unfold w856042
  rw [Nat.primeFactors_pow m hN]
  exact Nat.le_of_dvd hm (Nat.prod_primeFactors_dvd m)

theorem w936833 {κ C N A B A' B' : ℕ} (h : w729694 4 κ C) (hN : N ≠ 0)
    (hA : 0 < A) (hB : 0 < B) (hA' : 0 < A') (hB' : 0 < B')
    (hsum : A ^ N + B ^ N = A' ^ N + B' ^ N)
    (hg : Finset.univ.gcd ![(A : ℤ) ^ N, (B : ℤ) ^ N, -(A' : ℤ) ^ N, -(B' : ℤ) ^ N] = 1)
    (w573381 : w820413 ![(A : ℤ) ^ N, (B : ℤ) ^ N, -(A' : ℤ) ^ N, -(B' : ℤ) ^ N])
    (i : Fin 4) : (![A, B, A', B'] i) ^ N ≤ C * (A * B * A' * B') ^ κ := by
  have vec_zero : ![(A : ℤ) ^ N, (B : ℤ) ^ N, -(A' : ℤ) ^ N, -(B' : ℤ) ^ N] 0 = (A : ℤ) ^ N := rfl
  have w269137 : ![(A : ℤ) ^ N, (B : ℤ) ^ N, -(A' : ℤ) ^ N, -(B' : ℤ) ^ N] 1 = (B : ℤ) ^ N := rfl
  have w224264 : ![(A : ℤ) ^ N, (B : ℤ) ^ N, -(A' : ℤ) ^ N, -(B' : ℤ) ^ N] 2 = -(A' : ℤ) ^ N :=
    rfl
  have w882208 : ![(A : ℤ) ^ N, (B : ℤ) ^ N, -(A' : ℤ) ^ N, -(B' : ℤ) ^ N] 3 =
      -(B' : ℤ) ^ N := rfl
  have hz : ∑ j, ![(A : ℤ) ^ N, (B : ℤ) ^ N, -(A' : ℤ) ^ N, -(B' : ℤ) ^ N] j = 0 := by
    rw [Fin.sum_univ_four, vec_zero, w269137, w224264, w882208]
    have : ((A ^ N + B ^ N : ℕ) : ℤ) = ((A' ^ N + B' ^ N : ℕ) : ℤ) := by rw [hsum]
    push_cast at this
    linarith
  have w728137 : (∏ j, ![(A : ℤ) ^ N, (B : ℤ) ^ N, -(A' : ℤ) ^ N, -(B' : ℤ) ^ N] j).natAbs =
      (A * B * A' * B') ^ N := by
    rw [Fin.prod_univ_four, vec_zero, w269137, w224264, w882208]
    have : (A : ℤ) ^ N * (B : ℤ) ^ N * -(A' : ℤ) ^ N * -(B' : ℤ) ^ N =
        ((A * B * A' * B' : ℕ) : ℤ) ^ N := by
      push_cast; ring
    rw [this, Int.natAbs_pow, Int.natAbs_natCast]
  have hP : 0 < A * B * A' * B' := by positivity
  have w062432 : (w856042 (∏ j, ![(A : ℤ) ^ N, (B : ℤ) ^ N, -(A' : ℤ) ^ N, -(B' : ℤ) ^ N] j).natAbs
      : ℝ) ≤ (A * B * A' * B' : ℕ) := by
    rw [w728137]; exact_mod_cast w942496 hP hN
  have hi := h _ hz hg w573381 i
  rw [Real.rpow_natCast] at hi
  have hle : |((![(A : ℤ) ^ N, (B : ℤ) ^ N, -(A' : ℤ) ^ N, -(B' : ℤ) ^ N] i : ℤ) : ℝ)| ≤
      (C : ℝ) * ((A * B * A' * B' : ℕ) : ℝ) ^ κ :=
    hi.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) w062432 κ)
      (Nat.cast_nonneg _))
  have hc : |((![(A : ℤ) ^ N, (B : ℤ) ^ N, -(A' : ℤ) ^ N, -(B' : ℤ) ^ N] i : ℤ) : ℝ)| =
      ((![A, B, A', B'] i) ^ N : ℕ) := by
    fin_cases i <;> simp [abs_pow]
  rw [hc] at hle
  exact_mod_cast hle

end w316034

open w316034 in
theorem w284162 : w316034 := by
  intro κ C h N A B A' B' hA hB hA' hB' w188998 hsum hg w573381 w729679
  have hN : N ≠ 0 := by omega
  have hb := w936833 h hN hA hB hA' hB' hsum hg w573381
  set M := max (max A B) (max A' B') with w357003
  have w571516 : A ≤ M := le_trans (le_max_left _ _) (le_max_left _ _)
  have w332441 : B ≤ M := le_trans (le_max_right _ _) (le_max_left _ _)
  have w643214 : A' ≤ M := le_trans (le_max_left _ _) (le_max_right _ _)
  have w659073 : B' ≤ M := le_trans (le_max_right _ _) (le_max_right _ _)
  have hMN : M ^ N ≤ C * (A * B * A' * B') ^ κ := by
    rcases max_choice (max A B) (max A' B') with h1 | h1 <;> rw [w357003, h1]
    · rcases max_choice A B with h2 | h2 <;> rw [h2]
      · exact hb 0
      · exact hb 1
    · rcases max_choice A' B' with h2 | h2 <;> rw [h2]
      · exact hb 2
      · exact hb 3
  have hP : A * B * A' * B' ≤ M ^ 4 := by
    have := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul w571516 w332441) w643214) w659073
    simpa [pow_succ, mul_assoc] using this
  have hM2 : 2 ≤ M := by
    by_contra hlt
    have : A = A' := by omega
    exact w188998 this
  have w432643 : M ^ N ≤ C * M ^ (4 * κ) := by
    calc M ^ N ≤ C * (A * B * A' * B') ^ κ := hMN
      _ ≤ C * (M ^ 4) ^ κ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hP κ)
      _ = C * M ^ (4 * κ) := by rw [← pow_mul]
  have hsplit : M ^ N = M ^ (4 * κ) * M ^ (N - 4 * κ) := by
    rw [← pow_add]; congr 1; omega
  have hpos : 0 < M ^ (4 * κ) := by positivity
  have hle : M ^ (N - 4 * κ) ≤ C := by
    rw [hsplit, mul_comm C] at w432643
    exact Nat.le_of_mul_le_mul_left w432643 hpos
  have h2 : 2 ^ (C + 1) ≤ M ^ (N - 4 * κ) :=
    (Nat.pow_le_pow_right (by norm_num) (by omega)).trans (Nat.pow_le_pow_left hM2 _)
  have hC : C < 2 ^ (C + 1) := (Nat.lt_two_pow_self).trans (Nat.pow_lt_pow_right (by norm_num)
    (by omega))
  omega

end w439130.w409989.w451509
