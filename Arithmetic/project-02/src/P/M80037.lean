import P.M73727
import P.M96812

noncomputable section

open NumberField Module Polynomial

namespace w439130.w705092.w564828
open v746865

namespace w701720

theorem v560693 {s : ℂ} (hs : s ^ 2 = 2) (k : ℕ) : ∃ P Q : ℤ[X], ∀ z : ℂ,
    (z + s) ^ k = aeval z P + s * aeval z Q ∧ (z - s) ^ k = aeval z P - s * aeval z Q := by
  induction k with
  | zero => exact ⟨1, 0, fun z => by simp⟩
  | succ k ih =>
    obtain ⟨P, Q, h⟩ := ih
    refine ⟨X * P + C 2 * Q, P + X * Q, fun z => ?_⟩
    simp only [pow_succ, (h z).1, (h z).2, map_add, map_mul, aeval_X, map_ofNat]
    constructor
    · linear_combination aeval z Q * hs
    · linear_combination aeval z Q * hs

theorem w349238 (j : ℕ) : ∃ x y : ℕ, x ^ 2 + 1 = 2 * y ^ 2 ∧ j + 1 ≤ x := by
  induction j with
  | zero => exact ⟨1, 1, by norm_num, le_rfl⟩
  | succ j ih =>
    obtain ⟨x, y, h, hx⟩ := ih
    exact ⟨3 * x + 4 * y, 2 * x + 3 * y, by nlinarith, by omega⟩

theorem v022012 {f : ℤ[X]} {L : ℝ} (h : ∀ i, |(f.coeff i : ℝ)| ≤ L) : size f ≤ L := by
  have hL : 0 ≤ L := (abs_nonneg _).trans (h 0)
  rw [size, ← Nat.le_floor_iff hL]
  refine Finset.sup_le fun i _ => Nat.le_floor ?_
  rw [Nat.cast_natAbs, Int.cast_abs]
  exact h i

theorem w399913 (g P Q : ℤ[X]) {x y : ℕ} {t : ℝ} (ht : 1 ≤ t) (hx : x ≤ t) (hy : y ≤ t) :
    size (g - C 2 * (C (x : ℤ) * Q + C (y : ℤ) * P)) ≤ (1 + size g + 2 * size P + 2 * size Q) * t := by
  refine v022012 fun i => ?_
  have hg := w688864 g i
  have hP := mul_le_mul hy (w688864 P i) (abs_nonneg _) (by positivity)
  have hQ := mul_le_mul hx (w688864 Q i) (abs_nonneg _) (by positivity)
  have hg' := mul_le_mul_of_nonneg_left ht ((abs_nonneg _).trans hg)
  simp only [coeff_sub, coeff_add, coeff_C_mul]
  push_cast
  refine (abs_sub _ _).trans ?_
  have hsum := abs_add_le (x * (Q.coeff i : ℝ)) (y * (P.coeff i : ℝ))
  rw [abs_mul, abs_mul, Nat.abs_cast, Nat.abs_cast] at hsum
  rw [abs_mul, abs_two]
  linarith

end w701720

open w701720 in
theorem w458757 : w701720 := by
  intro e
  have hs : (√2 : ℂ) ^ 2 = 2 := by exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  obtain ⟨P, Q, hPQ⟩ := v560693 hs (2 * e)
  have hsize : ∀ g : ℤ[X], 0 ≤ size g := fun g => Nat.cast_nonneg _
  refine ⟨1 + size (X * (X ^ 2 - C 2) ^ e) + 2 * size P + 2 * size Q,
    by linarith [hsize (X * (X ^ 2 - C 2) ^ e), hsize P, hsize Q], fun M => ?_⟩
  obtain ⟨j, hj⟩ := exists_nat_ge M
  obtain ⟨x, y, hxy, hx⟩ := w349238 j
  have hx' : (j : ℝ) + 1 ≤ x := by exact_mod_cast hx
  have w432456 : (1 : ℝ) ≤ √2 := Real.one_le_sqrt.2 (by norm_num)
  have hy : (y : ℝ) ≤ y * √2 := le_mul_of_one_le_right (Nat.cast_nonneg y) w432456
  have hy₀ : (0 : ℝ) ≤ y := Nat.cast_nonneg y
  have w095346 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  refine ⟨x + y * √2, X * (X ^ 2 - C 2) ^ e - C 2 * (C (x : ℤ) * Q + C (y : ℤ) * P), by linarith,
    w399913 _ _ _ (by linarith) (by linarith) (by linarith), Polynomial.funext fun w => ?_⟩
  have hxy' : (x : ℂ) ^ 2 + 1 = 2 * y ^ 2 := by exact_mod_cast hxy
  push_cast
  generalize (√2 : ℂ) = s at hs hPQ ⊢
  have hinv : 1 / (2 * (x + y * s)) = (y * s - x) / 2 := by
    have hmul : (2 * (x + y * s)) * ((y * s - x) / 2) = 1 := by linear_combination y ^ 2 * hs - hxy'
    rw [one_div, inv_eq_of_mul_eq_one_right hmul]
  obtain ⟨w081924, hsub⟩ := hPQ (s * w)
  rw [← mul_add_one, mul_pow] at w081924
  rw [← mul_sub_one, mul_pow] at hsub
  have hsq : ((s * w) ^ 2 - 2) ^ e = s ^ (2 * e) * (w ^ 2 - 1) ^ e := by
    rw [pow_mul, ← mul_pow]
    congr 1
    linear_combination hs
  rw [eval_comp, eval_mul, eval_C, eval_X, eval_map, ← algebraMap_int_eq, ← aeval_def]
  simp only [v280951, hinv, map_sub, map_add, map_mul, map_pow, aeval_X, map_ofNat, map_natCast, eval_mul,
    eval_sub, eval_add, eval_pow, eval_C, eval_X, eval_one, hsq]
  linear_combination s * (x + y * s) / 2 * w081924 + s * (y * s - x) / 2 * hsub +
    (x * aeval (s * w) Q + y * aeval (s * w) P) * hs

end w439130.w705092.w564828
