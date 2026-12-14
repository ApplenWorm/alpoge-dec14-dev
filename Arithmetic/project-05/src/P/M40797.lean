module
public import P.M29757

public section

namespace w387988

private theorem w205384 (w491845 : w418395) {a : ℕ} (ha : 2 ≤ a)
    {b : ℤ} {c : ℝ} (hc : 0 < c) {n : ℕ} (hn : w958142 ((a : ℤ) ^ n + b).natAbs)
    (w062432 : c * (a : ℝ) ^ ((n : ℝ) * (1 - 1 / 4)) ≤ w325333 ((a : ℤ) ^ n + b)) :
    (a : ℝ) ^ n ≤ ((1 + |(b : ℝ)|) / c ^ 2) ^ 2 := by
  set t : ℝ := (a : ℝ) ^ ((n : ℝ) / 4) with ht
  have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have w038255 : 1 ≤ t := Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ a)) (by positivity)
  have w462571 (k : ℕ) : t ^ k = (a : ℝ) ^ ((n : ℝ) / 4 * k) := by
    rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul ha0]
  have h4 : (a : ℝ) ^ n = t ^ 4 := by
    rw [w462571, ← Real.rpow_natCast]
    congr 1
    push_cast
    ring
  have h3 : c * t ^ 3 ≤ w325333 ((a : ℤ) ^ n + b) := by
    convert w062432 using 3
    rw [w462571]
    congr 1
    push_cast
    ring
  have hsq : (w325333 ((a : ℤ) ^ n + b) : ℝ) ^ 2 ≤ t ^ 4 * (1 + |(b : ℝ)|) := by
    have hle : (w325333 ((a : ℤ) ^ n + b) : ℝ) ^ 2 ≤ (((a : ℤ) ^ n + b).natAbs : ℝ) := by
      exact_mod_cast w491845 2 _ hn
    rw [Nat.cast_natAbs, Int.cast_abs] at hle
    push_cast at hle
    have hb := abs_add_le ((a : ℝ) ^ n) (b : ℝ)
    rw [abs_of_nonneg (pow_nonneg ha0 n), h4] at hb
    rw [h4] at hle
    nlinarith [abs_nonneg (b : ℝ), one_le_pow₀ (n := 4) w038255]
  have w404545 : 0 < t ^ 4 := by positivity
  have hct : c ^ 2 * t ^ 2 ≤ 1 + |(b : ℝ)| := by
    have w911673 : (c * t ^ 3) ^ 2 ≤ t ^ 4 * (1 + |(b : ℝ)|) :=
      (pow_le_pow_left₀ (by positivity) h3 2).trans hsq
    have : t ^ 4 * (c ^ 2 * t ^ 2) ≤ t ^ 4 * (1 + |(b : ℝ)|) := by nlinarith
    exact le_of_mul_le_mul_left this w404545
  have w342257 : t ^ 2 ≤ (1 + |(b : ℝ)|) / c ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  rw [h4, show t ^ 4 = (t ^ 2) ^ 2 by ring]
  exact pow_le_pow_left₀ (by positivity) w342257 2

theorem w006810 : w644196 := by
  intro w491845 w062432 a ha b hb
  obtain ⟨c, hc, hbound⟩ := w062432 a ha b hb (1 / 4) (by norm_num)
  refine (Set.finite_Iic ⌈((1 + |(b : ℝ)|) / c ^ 2) ^ 2⌉₊).subset fun n hn => ?_
  have w713276 : (a : ℤ) ^ n + b ≠ 0 := Int.natAbs_pos.mp hn.1
  have hle := w205384 w491845 ha hc hn (hbound n w713276)
  have hlt : (n : ℝ) < (a : ℝ) ^ n :=
    calc (n : ℝ) < (2 : ℝ) ^ n := by exact_mod_cast Nat.lt_two_pow_self
      _ ≤ (a : ℝ) ^ n := pow_le_pow_left₀ zero_le_two (by exact_mod_cast ha) n
  exact Nat.cast_le.mp ((hlt.trans_le hle).le.trans (Nat.le_ceil _))

end w387988
