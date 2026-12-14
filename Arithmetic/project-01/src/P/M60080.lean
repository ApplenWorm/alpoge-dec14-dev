module
public import P.M22359

public section

namespace w387988

open w351061

private lemma w994180 {ε K K' : ℝ} (h : w481361 ε K) (hK : K ≤ K') : w481361 ε K' := by
  intro a b c ha hb hab habc
  exact (h a b c ha hb hab habc).trans
    (mul_le_mul_of_nonneg_right hK (Real.rpow_nonneg (Nat.cast_nonneg _) _))

private lemma w985028 (x y k : ℤ) :
    |(x : ℝ)| ^ 3 ≤ ((max (max (|x| ^ 3) (y ^ 2)) |k| : ℤ) : ℝ) := by
  have h : |x| ^ 3 ≤ max (max (|x| ^ 3) (y ^ 2)) |k| :=
    le_trans (le_max_left _ _) (le_max_left _ _)
  exact_mod_cast h

private lemma w810301 (ε K : ℝ) (hε : ε < 1 / 5) (hK : w831085 ε K) (x y : ℤ)
    (hxy : x ^ 3 ≠ y ^ 2) :
    |(x : ℝ)| ^ ((1 - 5 * ε) / 2) ≤ K * |((x ^ 3 - y ^ 2 : ℤ) : ℝ)| ^ (1 + ε) := by
  have he : 0 ≤ (1 - 5 * ε) / 6 := by linarith
  have h1 : (|(x : ℝ)| ^ 3) ^ ((1 - 5 * ε) / 6) ≤
      ((max (max (|x| ^ 3) (y ^ 2)) |x ^ 3 - y ^ 2| : ℤ) : ℝ) ^ ((1 - 5 * ε) / 6) :=
    Real.rpow_le_rpow (by positivity) (w985028 x y _) he
  have h2 : (|(x : ℝ)| ^ 3) ^ ((1 - 5 * ε) / 6) = |(x : ℝ)| ^ ((1 - 5 * ε) / 2) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _)]
    congr 1
    push_cast
    ring
  rw [← h2]
  exact h1.trans (hK x y hxy)

private lemma w096421 (c : ℝ) (hc : 0 < c) :
    (1 - 5 * (1 / (36 * c + 5))) / 2 = 18 * c / (36 * c + 5) := by
  have h : 36 * c + 5 ≠ 0 := by linarith
  field_simp
  ring

private lemma w268921 (c : ℝ) (hc : 0 < c) :
    (1 + 1 / (36 * c + 5)) * ((36 * c + 5) / (18 * c)) = 2 + 1 / (3 * c) := by
  have h : 36 * c + 5 ≠ 0 := by linarith
  have h' : c ≠ 0 := hc.ne'
  field_simp
  ring

theorem w972232 : w811604 := by
  intro hInt w552858 K hK m x y hxy
  set ε : ℝ := 1 / ((w865801 m : ℝ) + 1) with hε
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  set c : ℝ := (m : ℝ) + 1 with hc
  have hc1 : 1 ≤ c := by linarith
  have hc0 : 0 < c := by linarith
  have w168476 : ε = 1 / (36 * c + 5) := by
    rw [hε, hc, w865801]
    push_cast
    ring
  have hε0 : 0 < ε := by rw [w168476]; positivity
  have w992630 : ε < 1 / 5 := by
    rw [w168476, div_lt_div_iff₀ (by linarith) (by norm_num)]
    linarith
  set K' : ℕ := max (K (w865801 m)) 1 with hK'
  have hK1 : (1 : ℝ) ≤ K' := by exact_mod_cast le_max_right _ _
  have w188020 : w481361 ε K' :=
    w994180 (hK (w865801 m)) (by exact_mod_cast le_max_left _ _)
  have w121660 : w831085 ε K' := w552858 ε K' hε0 w992630 hK1 (hInt ε K' w188020)
  set a : ℝ := (1 - 5 * ε) / 2 with ha
  have w562902 : a = 18 * c / (36 * c + 5) := by rw [ha, w168476]; exact w096421 c hc0
  have ha0 : 0 < a := by rw [w562902]; positivity
  have w457028 : a⁻¹ = (36 * c + 5) / (18 * c) := by rw [w562902, inv_div]
  have w924511 : a⁻¹ ≤ 3 := by
    rw [w457028, div_le_iff₀ (by positivity)]
    linarith
  have w354342 : (1 + ε) * a⁻¹ = 2 + 1 / (3 * c) := by
    rw [w457028, w168476]; exact w268921 c hc0
  set k : ℝ := |((x ^ 3 - y ^ 2 : ℤ) : ℝ)| with hk
  have w578897 : 1 ≤ k := by
    have h : (1 : ℤ) ≤ |x ^ 3 - y ^ 2| := Int.one_le_abs (sub_ne_zero.mpr hxy)
    rw [hk, ← Int.cast_abs]
    exact_mod_cast h
  have w532320 : 0 < k := by linarith
  have w137697 : |(x : ℝ)| ^ a ≤ K' * k ^ (1 + ε) := w810301 ε K' w992630 w121660 x y hxy
  have hK0 : (0 : ℝ) ≤ K' := by linarith
  have hconst : ((w005530 K m : ℕ) : ℝ) = (K' : ℝ) ^ (3 : ℝ) := by
    rw [w005530, ← hK']
    push_cast
    exact (Real.rpow_natCast (K' : ℝ) 3).symm
  have w182131 : (K' : ℝ) ^ a⁻¹ ≤ (K' : ℝ) ^ (3 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hK1 w924511
  have hkle : k ^ (2 + 1 / (3 * c)) ≤ k ^ (2 + 1 / c) := by
    refine Real.rpow_le_rpow_of_exponent_le w578897 ?_
    have : 1 / (3 * c) ≤ 1 / c := one_div_le_one_div_of_le hc0 (by linarith)
    linarith
  rw [hconst]
  calc |(x : ℝ)| = (|(x : ℝ)| ^ a) ^ a⁻¹ :=
        (Real.rpow_rpow_inv (abs_nonneg _) ha0.ne').symm
    _ ≤ (K' * k ^ (1 + ε)) ^ a⁻¹ :=
        Real.rpow_le_rpow (Real.rpow_nonneg (abs_nonneg _) _) w137697 (inv_nonneg.mpr ha0.le)
    _ = (K' : ℝ) ^ a⁻¹ * k ^ ((1 + ε) * a⁻¹) := by
        rw [Real.mul_rpow hK0 (Real.rpow_nonneg w532320.le _), ← Real.rpow_mul w532320.le]
    _ = (K' : ℝ) ^ a⁻¹ * k ^ (2 + 1 / (3 * c)) := by rw [w354342]
    _ ≤ (K' : ℝ) ^ (3 : ℝ) * k ^ (2 + 1 / c) :=
        mul_le_mul w182131 hkle (Real.rpow_nonneg w532320.le _) (Real.rpow_nonneg hK0 _)

end w387988
