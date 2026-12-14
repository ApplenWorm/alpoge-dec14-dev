module
public import P.M29757

@[expose] public section

namespace w387988

open w351061

private lemma w036158 (m : ℕ) :
    2 * (Nat.fib (m + 2) : ℤ) - Nat.fib (m + 1) = ((Nat.fib (m + 1) + 2 * Nat.fib m : ℕ) : ℤ) := by
  rw [Nat.fib_add_two]
  push_cast
  ring

private lemma w142164 (w062432 : w443720) {L F : ℕ} (hL : 0 < L) :
    w856042 ((L * F * 2) ^ 2 * 5) ≤ 10 * L * w856042 F := by
  obtain ⟨hmul, w462571, hle, -⟩ := w062432
  calc w856042 ((L * F * 2) ^ 2 * 5) ≤ w856042 ((L * F * 2) ^ 2) * w856042 5 := hmul _ _
    _ = w856042 (L * F * 2) * w856042 5 := by rw [w462571 _ 2 two_pos]
    _ ≤ w856042 L * w856042 F * w856042 2 * w856042 5 := by
        gcongr
        exact (hmul _ _).trans (Nat.mul_le_mul_right _ (hmul _ _))
    _ ≤ L * w856042 F * 2 * 5 := by
        gcongr
        exacts [hle L hL, hle 2 two_pos, hle 5 (by norm_num)]
    _ = 10 * L * w856042 F := by ring

theorem w335481 : w407305 := by
  intro w062432 w093425 ε K hε hK n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  set F := Nat.fib (m + 1)
  set L := Nat.fib (m + 1) + 2 * Nat.fib m
  have hF : 0 < F := Nat.fib_pos.2 (Nat.succ_pos m)
  have hL : 0 < L := by omega
  have w643367 : L ≤ 3 * F := by
    have := Nat.fib_le_fib_succ (n := m)
    omega
  have w759487 : (L : ℤ) ^ 2 + -(5 * (F : ℤ) ^ 2) + -(4 * (-1) ^ (m + 1)) = 0 := by
    have := w093425 (m + 1)
    rw [w036158] at this
    linear_combination this
  have hb : -(5 * (F : ℤ) ^ 2) ≠ 0 := neg_ne_zero.2 (by positivity)
  have hc : -(4 * (-1 : ℤ) ^ (m + 1)) ≠ 0 := by simp
  have hbound := hK _ _ _ w759487 (by positivity) hb hc
  set g := Int.gcd ((L : ℤ) ^ 2) (-(5 * (F : ℤ) ^ 2))
  have w783857 : (g : ℤ) ∣ -(4 * (-1) ^ (m + 1)) := by
    have : -(4 * (-1 : ℤ) ^ (m + 1)) = -((L : ℤ) ^ 2 + -(5 * (F : ℤ) ^ 2)) := by linarith
    rw [this]
    exact (dvd_add (Int.gcd_dvd_left _ _) (Int.gcd_dvd_right _ _)).neg_right
  have w504046 : g ≤ 4 := by
    have := Nat.le_of_dvd (by norm_num) (Int.natAbs_dvd_natAbs.2 w783857)
    simpa [Int.natAbs_mul, Int.natAbs_pow] using this
  set q := (L : ℤ) ^ 2 / g * (-(5 * (F : ℤ) ^ 2) / g) * (-(4 * (-1) ^ (m + 1)) / g)
  have hrq : w325333 q ≤ 30 * F * w856042 F := by
    have hq : q ∣ (((L * F * 2) ^ 2 * 5 : ℕ) : ℤ) * (-1) ^ (m + 1) := by
      have ha : (g : ℤ) ∣ (L : ℤ) ^ 2 := Int.gcd_dvd_left _ _
      have hb' : (g : ℤ) ∣ -(5 * (F : ℤ) ^ 2) := Int.gcd_dvd_right _ _
      have h := mul_dvd_mul (mul_dvd_mul (Int.ediv_dvd_of_dvd ha) (Int.ediv_dvd_of_dvd hb'))
        (Int.ediv_dvd_of_dvd w783857)
      convert h using 1
      push_cast
      ring
    have w419551 : q.natAbs ∣ (L * F * 2) ^ 2 * 5 := by
      simpa [Int.natAbs_mul, Int.natAbs_pow] using Int.natAbs_dvd_natAbs.2 hq
    calc w325333 q = w856042 q.natAbs := rfl
      _ ≤ w856042 ((L * F * 2) ^ 2 * 5) := w062432.2.2.2 _ _ w419551 (by positivity)
      _ ≤ 10 * L * w856042 F := w142164 w062432 hL
      _ ≤ 10 * (3 * F) * w856042 F := by gcongr
      _ = 30 * F * w856042 F := by ring
  have hmax : (((F : ℤ) ^ 2 : ℤ) : ℝ) ≤
      ((max |(L : ℤ) ^ 2| (max |-(5 * (F : ℤ) ^ 2)| |-(4 * (-1 : ℤ) ^ (m + 1))|) : ℤ) : ℝ) := by
    refine Int.cast_le.2 (le_max_of_le_right (le_max_of_le_left ?_))
    rw [abs_neg, abs_of_nonneg (by positivity)]
    nlinarith
  have hK0 : 0 ≤ K := by
    by_contra h
    have : K * g * (w325333 q : ℝ) ^ (1 + ε) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (not_le.1 h).le
        (by positivity)) (by positivity)
    have : (0 : ℝ) < (((F : ℤ) ^ 2 : ℤ) : ℝ) := by positivity
    linarith
  calc (F : ℝ) ^ 2 = (((F : ℤ) ^ 2 : ℤ) : ℝ) := by push_cast; rfl
    _ ≤ K * g * (w325333 q : ℝ) ^ (1 + ε) := hmax.trans hbound
    _ ≤ K * 4 * ((30 * F * w856042 F : ℕ) : ℝ) ^ (1 + ε) := by
        gcongr
        exact_mod_cast w504046
    _ = 4 * K * (30 * (F : ℝ) * w856042 F) ^ (1 + ε) := by push_cast; ring

end w387988
