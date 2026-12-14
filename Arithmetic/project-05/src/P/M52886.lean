module

public import P.M82168

@[expose] public section

namespace w387988.w902596

open Polynomial Finset

private theorem w376017 (P : ℤ[X]) (M : ℕ) (hM : ∀ i, |P.coeff i| ≤ (M : ℤ)) (x : ℤ) :
    |P.eval x| ≤ (P.natDegree + 1) * M * max 1 |x| ^ P.natDegree := by
  rw [eval_eq_sum_range]
  calc |∑ i ∈ range (P.natDegree + 1), P.coeff i * x ^ i|
      ≤ ∑ i ∈ range (P.natDegree + 1), |P.coeff i * x ^ i| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ range (P.natDegree + 1), (M : ℤ) * max 1 |x| ^ P.natDegree := by
      refine sum_le_sum fun i hi => ?_
      rw [abs_mul, abs_pow]
      gcongr
      · exact hM i
      · calc |x| ^ i ≤ max 1 |x| ^ i := by gcongr; exact le_max_right _ _
          _ ≤ max 1 |x| ^ P.natDegree :=
            pow_le_pow_right₀ (le_max_left _ _) (Nat.lt_succ_iff.mp (mem_range.mp hi))
    _ = (P.natDegree + 1) * M * max 1 |x| ^ P.natDegree := by
      rw [sum_const, card_range, nsmul_eq_mul]
      push_cast
      ring

private theorem w210032 (P : ℤ[X]) (M : ℕ) (hd : 1 ≤ P.natDegree)
    (hM : ∀ i, |P.coeff i| ≤ (M : ℤ)) (x : ℤ) : |x| ≤ M + |P.eval x| := by
  by_contra! h
  set d := P.natDegree
  set t := |x|
  set S := ∑ i ∈ range d, t ^ i
  have hS : 1 ≤ S := calc
    (1 : ℤ) = t ^ 0 := (pow_zero t).symm
    _ ≤ S := single_le_sum (f := (t ^ ·)) (fun i _ => by positivity) (mem_range.mpr hd)
  have hlead : 1 ≤ |P.leadingCoeff| :=
    Int.one_le_abs (leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt hd))
  have hsplit : P.leadingCoeff * x ^ d = P.eval x - ∑ i ∈ range d, P.coeff i * x ^ i := by
    rw [eval_eq_sum_range, sum_range_succ, coeff_natDegree]
    ring
  have w800715 : |∑ i ∈ range d, P.coeff i * x ^ i| ≤ M * S := by
    rw [mul_sum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
    rw [abs_mul, abs_pow]
    exact mul_le_mul_of_nonneg_right (hM i) (by positivity)
  have w969259 : (t - 1) * S = t ^ d - 1 := mul_geom_sum t d
  have key : t ^ d ≤ t ^ d - 1 :=
    calc t ^ d ≤ |P.leadingCoeff| * t ^ d := le_mul_of_one_le_left (by positivity) hlead
      _ = |P.eval x - ∑ i ∈ range d, P.coeff i * x ^ i| := by rw [← hsplit, abs_mul, abs_pow]
      _ ≤ |P.eval x| + M * S := (abs_sub _ _).trans (by gcongr)
      _ ≤ (M + |P.eval x|) * S := by nlinarith [abs_nonneg (P.eval x)]
      _ ≤ (t - 1) * S := by gcongr; omega
      _ = t ^ d - 1 := w969259
  omega

theorem w207417 : w596497 :=
  fun P M hd hM x => ⟨w376017 P M hM x, w210032 P M hd hM x⟩

end w387988.w902596
