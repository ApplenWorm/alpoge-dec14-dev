module
public import P.M29757

@[expose] public section

namespace w387988

private theorem w953532 {x : ℤ} (hx : x ≠ 0) (n : ℕ) : w223414 n (x ^ n).natAbs := by
  refine ⟨Int.natAbs_pos.mpr (pow_ne_zero n hx), fun l hl hdvd => ?_⟩
  rw [Int.natAbs_pow] at hdvd ⊢
  exact pow_dvd_pow_of_dvd (hl.dvd_of_dvd_pow hdvd) n

private theorem w235355 {x y z : ℤ} (h : Int.gcd (Int.gcd x y) z = 1) (n : ℕ) :
    Int.gcd (Int.gcd (x ^ n) (y ^ n)) (z ^ n) = 1 := by
  simp only [Int.gcd_eq_natAbs, Int.natAbs_pow, Int.natAbs_natCast] at h ⊢
  rw [Nat.pow_gcd_pow]
  exact Nat.Coprime.pow n n h

private theorem w121329 {D t : ℤ} (hD : D ≠ 0) (ht : 2 ≤ |t|) (n : ℕ) :
    (2 : ℝ) ^ n ≤ |(D : ℝ) * ((t ^ n : ℤ) : ℝ)| := by
  have hD' : (1 : ℝ) ≤ |(D : ℝ)| := by exact_mod_cast Int.one_le_abs hD
  have ht' : (2 : ℝ) ≤ |(t : ℝ)| := by exact_mod_cast ht
  rw [Int.cast_pow, abs_mul, abs_pow]
  calc (2 : ℝ) ^ n ≤ |(t : ℝ)| ^ n := pow_le_pow_left₀ (by norm_num) ht' n
    _ ≤ |(D : ℝ)| * |(t : ℝ)| ^ n := le_mul_of_one_le_left (by positivity) hD'

theorem w310162 : w542474 := by
  rintro ⟨K, hK⟩ A B C hA hB hC
  obtain ⟨N, hN⟩ := exists_nat_gt ((K * |(A : ℝ) * B * C| ^ (2 + 1 / 6 : ℝ)) ^ 2)
  refine ⟨max 7 N, fun n hn x y z hxyz hgcd heq => ?_⟩
  have hx : x ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hxyz)
  have hy : y ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hxyz)
  have hz : z ≠ 0 := right_ne_zero_of_mul hxyz
  have hbound := hK A B C (x ^ n) (y ^ n) (z ^ n) n n n (by omega) (by omega) (by omega)
    (by simp [hA, hB, hC, hx, hy, hz]) (w235355 hgcd n) (w953532 hx n)
    (w953532 hy n) (w953532 hz n) heq
  by_contra w713276
  have htwo : 2 ≤ |x| ∨ 2 ≤ |y| ∨ 2 ≤ |z| := by
    by_contra! h
    have := Int.one_le_abs hx
    have := Int.one_le_abs hy
    have := Int.one_le_abs hz
    exact w713276 (by rw [abs_mul, abs_mul, show |x| = 1 by omega, show |y| = 1 by omega,
      show |z| = 1     by omega]; rfl)
  set M := max |(A : ℝ) * ((x ^ n : ℤ) : ℝ)|
    (max |(B : ℝ) * ((y ^ n : ℤ) : ℝ)| |(C : ℝ) * ((z ^ n : ℤ) : ℝ)|)
  have hM : (2 : ℝ) ^ n ≤ M := by
    rcases htwo with h | h | h
    · exact (w121329 hA h n).trans (le_max_left _ _)
    · exact (w121329 hB h n).trans ((le_max_left _ _).trans (le_max_right _ _))
    · exact (w121329 hC h n).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hM1 : 1 ≤ M := (one_le_pow₀ (by norm_num)).trans hM
  have w610931 : (7 : ℝ) ≤ n := by exact_mod_cast le_of_max_le_left hn
  have hinv : (1 : ℝ) / n ≤ 1 / 7 := one_div_le_one_div_of_le (by norm_num) w610931
  have w354342 : (1 : ℝ) / 2 ≤ 1 - (1 + 1 / 6) * ((1 : ℝ) / n + 1 / n + 1 / n) := by linarith
  have w977415 : √M ≤ K * |(A : ℝ) * B * C| ^ (2 + 1 / 6 : ℝ) := by
    rw [Real.sqrt_eq_rpow]
    exact (Real.rpow_le_rpow_of_exponent_le hM1 w354342).trans hbound
  have hnN : (N : ℝ) ≤ n := by exact_mod_cast le_of_max_le_right hn
  have hn2 : (n : ℝ) < 2 ^ n := by exact_mod_cast Nat.lt_two_pow_self
  linarith [(Real.sqrt_le_iff.mp w977415).2]

end w387988
