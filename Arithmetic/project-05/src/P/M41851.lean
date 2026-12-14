module
public import P.M82168

public section

namespace w387988.w902596

open w351061

private theorem w540920 (m : ℕ) : 2 ^ m ≤ Nat.fib (2 * m + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 : Nat.fib (2 * m + 1) ≤ Nat.fib (2 * m + 1 + 1) := Nat.fib_le_fib_succ
    rw [show 2 * (m + 1) + 1 = 2 * m + 1 + 2 by ring, Nat.fib_add_two, pow_succ]
    omega

private theorem w962031 {m y : ℕ} (hm : 0 < m)
    (h : ∀ p : ℕ, p.Prime → p ∣ m → ¬ p ^ 2 ∣ m → p ≤ y) : w856042 m ^ 2 ≤ m * 4 ^ y := by
  set P := Nat.gcd m (primorial y) with hP
  have hP0 : 0 < P := Nat.gcd_pos_of_pos_left _ hm
  have w491845 : w223414 2 (m * P) := by
    refine ⟨by positivity, fun l hl hlm => ?_⟩
    have hl' : l ∣ m := (hl.dvd_mul.1 hlm).elim id fun h' => h'.trans (Nat.gcd_dvd_left _ _)
    by_cases hsq : l ^ 2 ∣ m
    · exact hsq.mul_right _
    · rw [sq]
      refine mul_dvd_mul hl' (Nat.dvd_gcd hl' (Finset.dvd_prod_of_mem _ ?_))
      exact Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.lt_succ_of_le (h l hl hl' hsq)), hl⟩
  calc w856042 m ^ 2 ≤ w856042 (m * P) ^ 2 :=
        Nat.pow_le_pow_left (w371999.2.2.2 _ _ (dvd_mul_right _ _) w491845.1.ne') 2
    _ ≤ m * P := w447365 2 _ w491845
    _ ≤ m * 4 ^ y := Nat.mul_le_mul_left m
        ((Nat.gcd_le_right _ (primorial_pos y)).trans (primorial_le_four_pow y))

theorem w551401 : w094369 := by
  intro K hK y n hn
  by_contra hcon
  have hF : 0 < Nat.fib n := Nat.fib_pos.2 (by omega)
  have w062432 := w962031 (y := y) hF fun p hp h1 h2 => not_lt.1 fun h3 => hcon ⟨p, hp, h3, h1, h2⟩
  have w800715 : 2 ^ (39 + 4 * Nat.log 2 K + 5 * y) ≤ Nat.fib n :=
    (w540920 _).trans (Nat.fib_mono (by omega))
  have w688553 := hK n (by omega)
  generalize Nat.fib n = F at hF w062432 w800715 w688553
  generalize w856042 F = R at w062432 w688553
  have w911673 : (F ^ 2) ^ 6 ≤ (4 * K) ^ 6 * (30 * F * R) ^ 7 := by
    have h1 := pow_le_pow_left₀ (by positivity) w688553 6
    rw [mul_pow (4 * (K : ℝ)), ← Real.rpow_natCast (_ ^ (1 + 1 / (((5 : ℕ) : ℝ) + 1))),
      ← Real.rpow_mul (by positivity), show (1 + 1 / (((5 : ℕ) : ℝ) + 1)) * ((6 : ℕ) : ℝ) = ((7 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast] at h1
    exact_mod_cast h1
  have hK2 : K ≤ 2 ^ (Nat.log 2 K + 1) := (Nat.lt_pow_succ_log_self (by norm_num) K).le
  have h3 : F ^ 21 * F ^ 3 ≤ F ^ 21 * 2 ^ (106 + 12 * Nat.log 2 K + 14 * y) := by
    calc F ^ 21 * F ^ 3 = ((F ^ 2) ^ 6) ^ 2 := by ring
      _ ≤ ((4 * K) ^ 6 * (30 * F * R) ^ 7) ^ 2 := Nat.pow_le_pow_left w911673 2
      _ = (4 * K) ^ 12 * 30 ^ 14 * F ^ 14 * (R ^ 2) ^ 7 := by ring
      _ ≤ (4 * 2 ^ (Nat.log 2 K + 1)) ^ 12 * 32 ^ 14 * F ^ 14 * (F * 4 ^ y) ^ 7 := by gcongr; norm_num
      _ = F ^ 21 * 2 ^ (106 + 12 * Nat.log 2 K + 14 * y) := by
        rw [show (4 : ℕ) ^ y = 2 ^ y * 2 ^ y from mul_pow 2 2 y]
        ring
  have h4 := (Nat.pow_le_pow_left w800715 3).trans (Nat.le_of_mul_le_mul_left h3 (by positivity))
  rw [← pow_mul, Nat.pow_le_pow_iff_right (by norm_num)] at h4
  omega

end w387988.w902596
