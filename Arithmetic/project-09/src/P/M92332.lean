module
public import P.M73884

@[expose] public section

noncomputable section
namespace w439130.V.v651840
open Polynomial Finset

theorem w829576 {M : Type} [Field M] [CharZero M] (D : Derivation ℚ M M) (f : M[X]) (x : M) :
    D (f.eval x) = f.derivative.eval x * D x + ∑ j ∈ range (f.natDegree + 1), D (f.coeff j) * x ^ j := by
  rw [eval_eq_sum_range, map_sum, derivative_eval, sum_over_range _ (fun n => by simp), sum_mul,
    ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [Derivation.leibniz, Derivation.leibniz_pow]
  simp only [smul_eq_mul, nsmul_eq_mul]
  ring

theorem w696646 {M : Type} [Field M] [CharZero M] (D : Derivation ℚ M M) (f : M[X]) (x : M) (hf : f.eval x = 0)
    (hW : x * f.derivative.eval x ≠ 0) (k : ℕ) (hk : f.coeff k ≠ 0) :
    D x / x = -∑ j ∈ range (f.natDegree + 1), D (f.coeff j / f.coeff k) / (f.coeff j / f.coeff k) *
      (f.coeff j * x ^ j / (x * f.derivative.eval x)) := by
  have hx : x ≠ 0 := left_ne_zero_of_mul hW
  have hd : f.derivative.eval x ≠ 0 := right_ne_zero_of_mul hW
  have w220495 : ∀ j, D (f.coeff j) = f.coeff j / f.coeff k * D (f.coeff k) +
      D (f.coeff j / f.coeff k) / (f.coeff j / f.coeff k) * f.coeff j := by
    intro j
    by_cases hj : f.coeff j = 0
    · simp [hj]
    · have hb : f.coeff j / f.coeff k ≠ 0 := div_ne_zero hj hk
      conv_lhs => rw [show f.coeff j = f.coeff j / f.coeff k * f.coeff k by field_simp]
      rw [Derivation.leibniz]
      simp only [smul_eq_mul]
      field_simp
  have hsum : ∑ j ∈ range (f.natDegree + 1), D (f.coeff j) * x ^ j =
      ∑ j ∈ range (f.natDegree + 1), D (f.coeff j / f.coeff k) / (f.coeff j / f.coeff k) *
        (f.coeff j * x ^ j) := by
    have h0 : ∑ j ∈ range (f.natDegree + 1), f.coeff j / f.coeff k * D (f.coeff k) * x ^ j = 0 := by
      rw [show (∑ j ∈ range (f.natDegree + 1), f.coeff j / f.coeff k * D (f.coeff k) * x ^ j) =
          D (f.coeff k) / f.coeff k * ∑ j ∈ range (f.natDegree + 1), f.coeff j * x ^ j by
        rw [mul_sum]; refine sum_congr rfl fun j _ => ?_; ring, ← eval_eq_sum_range, hf, mul_zero]
    rw [sum_congr rfl fun j _ => show D (f.coeff j) * x ^ j = f.coeff j / f.coeff k * D (f.coeff k) * x ^ j +
        D (f.coeff j / f.coeff k) / (f.coeff j / f.coeff k) * (f.coeff j * x ^ j) by rw [w220495 j]; ring,
      sum_add_distrib, h0, zero_add]
  have key := w829576 D f x
  rw [hf, map_zero, hsum] at key
  rw [show (∑ j ∈ range (f.natDegree + 1), D (f.coeff j / f.coeff k) / (f.coeff j / f.coeff k) *
      (f.coeff j * x ^ j / (x * f.derivative.eval x))) =
      (∑ j ∈ range (f.natDegree + 1), D (f.coeff j / f.coeff k) / (f.coeff j / f.coeff k) *
        (f.coeff j * x ^ j)) / (x * f.derivative.eval x) by
    rw [sum_div]; refine sum_congr rfl fun j _ => ?_; ring]
  rw [eq_neg_iff_add_eq_zero, div_add_div _ _ hx hW, div_eq_zero_iff]
  left
  linear_combination (-x) * key

theorem w925191 : w157996 := by
  intro M _ _ O strict D f x hf hW hdom w463900
  set v := O.valuation
  set W := x * f.derivative.eval x with w591657
  have hx : x ≠ 0 := left_ne_zero_of_mul hW
  have w029106 : f ≠ 0 := by
    rintro rfl
    simp [W] at hW
  have w546108 : 0 < v W := (Valuation.pos_iff v).mpr hW
  have hr : ∀ j, v (f.coeff j * x ^ j / W) ≤ 1 := fun j => by
    rw [map_div₀, div_le_one₀ w546108]
    exact hdom j
  obtain ⟨k, -, hmax⟩ := exists_max_image (range (f.natDegree + 1)) (fun j => v (f.coeff j))
    ⟨0, by simp⟩
  have hak : f.coeff k ≠ 0 := by
    intro h0
    have hN := hmax f.natDegree (self_mem_range_succ _)
    simp only [h0, map_zero] at hN
    exact leadingCoeff_ne_zero.mpr w029106 ((v.zero_iff).mp (le_antisymm hN zero_le))
  have hsum := w696646 D f x hf hW k hak
  refine ⟨?_, fun hs hx1 => ?_⟩
  · rw [hsum, Valuation.map_neg]
    refine v.map_sum_le fun j _ => ?_
    rw [map_mul]
    exact mul_le_one' (w463900 j k).1 (hr j)
  · rw [hsum, Valuation.map_neg]
    refine v.map_sum_lt one_ne_zero fun j hj => ?_
    rw [map_mul]
    by_cases hb : v (f.coeff j / f.coeff k) = 1
    · exact (mul_le_of_le_one_right' (hr j)).trans_lt ((w463900 j k).2 hs hb)
    · have hb1 : v (f.coeff j / f.coeff k) ≤ 1 := by
        rw [map_div₀, div_le_one₀ ((Valuation.pos_iff v).mpr hak)]
        exact hmax j hj
      have w877478 : v (f.coeff j * x ^ j / W) ≤ v (f.coeff j / f.coeff k) := by
        rw [show f.coeff j * x ^ j / W = f.coeff j / f.coeff k * (f.coeff k * x ^ k / W) * (x ^ j / x ^ k) by
          field_simp]
        rw [map_mul, map_mul, map_div₀ v (x ^ j), map_pow, map_pow, hx1]
        simp only [one_pow, div_one, mul_one]
        exact mul_le_of_le_one_right' (hr k)
      exact (mul_le_of_le_one_left' (w463900 j k).1).trans_lt (w877478.trans_lt (lt_of_le_of_ne hb1 hb))

end w439130.V.v651840
