module
public import P.M82168

@[expose] public section

namespace w387988.w902596

open Polynomial Finset

private theorem w478890 (P : ℤ[X]) (e : ℕ) (hP : P.natDegree = e + 2)
    (x : ℤ) :
    ((e + 2 : ℕ) : ℤ) ^ (e + 2) * P.coeff (e + 2) ^ (e + 1) * P.eval x -
        (((e + 2 : ℕ) : ℤ) * P.coeff (e + 2) * x + P.coeff (e + 1)) ^ (e + 2) =
      ∑ i ∈ range (e + 1),
          ((e + 2 : ℕ) : ℤ) ^ (e + 2) * P.coeff (e + 2) ^ (e + 1) * (P.coeff i * x ^ i) -
        ∑ i ∈ range (e + 1), (((e + 2 : ℕ) : ℤ) * P.coeff (e + 2) * x) ^ i *
          P.coeff (e + 1) ^ (e + 2 - i) * ((e + 2).choose i : ℤ) := by
  rw [eval_eq_sum_range, hP, add_pow, mul_sum, sum_range_succ _ (e + 2),
    sum_range_succ _ (e + 2), sum_range_succ _ (e + 1), sum_range_succ _ (e + 1)]
  simp only [Nat.choose_self, Nat.choose_succ_self_right, Nat.sub_self,
    show e + 2 - (e + 1) = 1 by omega]
  push_cast
  simp only [mul_pow]
  ring

theorem w285025 : w657075 := by
  intro P e M hP hM x hx
  have ha : P.coeff (e + 2) ≠ 0 := by
    have h0 : P ≠ 0 := by
      rintro rfl
      simp at hP
    rw [← hP]
    exact leadingCoeff_ne_zero.mpr h0
  have hM1 : (1 : ℤ) ≤ M := (Int.one_le_abs ha).trans (hM _)
  have hx1 : 1 ≤ |x| := Int.one_le_abs hx
  have w278394 : ∀ i ∈ range (e + 1), i ≤ e := fun i hi => Nat.lt_succ_iff.mp (mem_range.mp hi)
  set D : ℤ := ((e + 2 : ℕ) : ℤ) with hD
  have hD0 : 0 ≤ D := by positivity
  have h1 : |∑ i ∈ range (e + 1),
        D ^ (e + 2) * P.coeff (e + 2) ^ (e + 1) * (P.coeff i * x ^ i)| ≤
      (e + 1) * D ^ (e + 2) * M ^ (e + 1) * M * |x| ^ e := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ i ∈ range (e + 1), |D ^ (e + 2) * P.coeff (e + 2) ^ (e + 1) * (P.coeff i * x ^ i)|
        ≤ ∑ _i ∈ range (e + 1), D ^ (e + 2) * M ^ (e + 1) * (M * |x| ^ e) := by
          refine sum_le_sum fun i hi => ?_
          simp only [abs_mul, abs_pow, abs_of_nonneg hD0]
          gcongr
          exacts [hM _, hM _, w278394 i hi]
      _ = (e + 1) * D ^ (e + 2) * M ^ (e + 1) * M * |x| ^ e := by
          rw [sum_const, card_range, nsmul_eq_mul]
          push_cast
          ring
  have h2 : |∑ i ∈ range (e + 1),
        (D * P.coeff (e + 2) * x) ^ i * P.coeff (e + 1) ^ (e + 2 - i) *
          ((e + 2).choose i : ℤ)| ≤ (D * M + M) ^ (e + 2) * |x| ^ e := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ i ∈ range (e + 1), |(D * P.coeff (e + 2) * x) ^ i * P.coeff (e + 1) ^ (e + 2 - i) *
          ((e + 2).choose i : ℤ)|
        ≤ ∑ i ∈ range (e + 1),
            (D * M) ^ i * M ^ (e + 2 - i) * ((e + 2).choose i : ℤ) * |x| ^ e := by
          refine sum_le_sum fun i hi => ?_
          simp only [abs_mul, abs_pow, abs_of_nonneg hD0, Nat.abs_cast, mul_pow]
          calc D ^ i * |P.coeff (e + 2)| ^ i * |x| ^ i * |P.coeff (e + 1)| ^ (e + 2 - i) *
                ((e + 2).choose i : ℤ)
              ≤ D ^ i * M ^ i * |x| ^ e * M ^ (e + 2 - i) * ((e + 2).choose i : ℤ) := by
                gcongr
                exacts [hM _, w278394 i hi, hM _]
            _ = D ^ i * M ^ i * M ^ (e + 2 - i) * ((e + 2).choose i : ℤ) * |x| ^ e := by ring
      _ ≤ ∑ i ∈ range (e + 2 + 1), (D * M) ^ i * M ^ (e + 2 - i) * ((e + 2).choose i : ℤ) *
          |x| ^ e := by
          refine sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) fun i _ _ => ?_
          positivity
      _ = (D * M + M) ^ (e + 2) * |x| ^ e := by rw [← sum_mul, add_pow]
  rw [w478890 P e hP x]
  refine (abs_sub _ _).trans ((add_le_add h1 h2).trans ?_)
  have w944241 : (1 : ℤ) ≤ (D + 1) * M := by nlinarith
  have w739702 : (e : ℤ) + 1 ≤ D + 1 := by
    rw [hD]
    push_cast
    linarith
  have hS : (w379068 (e + 2) M : ℤ) = 2 * ((D + 1) * M) ^ (e + 2 + 1) := by
    rw [hD, w379068]
    push_cast
    ring
  rw [← add_mul]
  calc ((e + 1) * D ^ (e + 2) * M ^ (e + 1) * M + (D * M + M) ^ (e + 2)) * |x| ^ e
      ≤ ((D + 1) * (D + 1) ^ (e + 2) * M ^ (e + 2) * M + ((D + 1) * M) ^ (e + 2 + 1)) *
          |x| ^ e := by
        rw [show D * M + M = (D + 1) * M by ring]
        have hA : (e + 1) * D ^ (e + 2) ≤ (D + 1) * (D + 1) ^ (e + 2) :=
          mul_le_mul w739702 (pow_le_pow_left₀ hD0 (by linarith) _) (by positivity) (by positivity)
        have hB : (M : ℤ) ^ (e + 1) ≤ M ^ (e + 2) := pow_le_pow_right₀ hM1 (by omega)
        gcongr ?_ * _
        exact add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul hA hB (by positivity)
          (by positivity)) (by positivity)) (pow_le_pow_right₀ w944241 (by omega))
      _ = (w379068 (e + 2) M : ℤ) * |x| ^ e := by
        rw [hS, mul_pow]
        ring

end w387988.w902596
