module

public import P.M81829

@[expose] public section

namespace w387988

private lemma w156687 (x k : ℤ) : 0 < w537826 x k := by
  unfold w537826
  refine Finset.prod_pos fun p hp => ?_
  have := Nat.pos_of_mem_primeFactors hp
  split_ifs
  · positivity
  · exact this

private lemma w655866 (x y : ℤ) (h : x ^ 3 ≠ y ^ 2) :
    (1 : ℝ) ≤ ((max (max (|x| ^ 3) (y ^ 2)) |x ^ 3 - y ^ 2| : ℤ) : ℝ) := by
  have hk : (1 : ℤ) ≤ |x ^ 3 - y ^ 2| := Int.one_le_abs (sub_ne_zero.2 h)
  have : (1 : ℤ) ≤ max (max (|x| ^ 3) (y ^ 2)) |x ^ 3 - y ^ 2| := le_max_of_le_right hk
  exact_mod_cast this

theorem w093142 : w141204 := by
  intro C hC x y w713276 w418967
  have h := hC 1 x y w713276 w418967
  set M : ℝ := ((max (max (|x| ^ 3) (y ^ 2)) |x ^ 3 - y ^ 2| : ℤ) : ℝ)
  set Q : ℝ := (w537826 x (x ^ 3 - y ^ 2) : ℝ) with w880091
  have hM1 : 1 ≤ M := w655866 x y w713276
  have w146387 : 1 ≤ Q := by
    have h0 : 1 ≤ w537826 x (x ^ 3 - y ^ 2) := w156687 _ _
    rw [w880091]
    exact_mod_cast h0
  have w307765 : 0 ≤ Q := by linarith
  have he : (6 + 1 / (((1 : ℕ) : ℝ) + 1)) = (13 / 2 : ℝ) := by norm_num
  rw [he] at h
  have w821773 : (1 : ℝ) ≤ (C 1 : ℝ) := by
    rcases Nat.eq_zero_or_pos (C 1) with h0 | hpos
    · rw [h0, Nat.cast_zero, zero_mul] at h
      linarith
    · exact_mod_cast hpos
  have w819175 : (0 : ℝ) ≤ (C 1 : ℝ) := by linarith
  have he1 : ((1 : ℝ) - 5 * (1 / 50)) / 6 = 3 / 20 := by norm_num
  have w441559 : (1 : ℝ) + 1 / 50 = 51 / 50 := by norm_num
  rw [he1, w441559]
  have hQp : (0 : ℝ) ≤ Q ^ (13 / 2 : ℝ) := Real.rpow_nonneg w307765 _
  calc M ^ (3 / 20 : ℝ) ≤ ((C 1 : ℝ) * Q ^ (13 / 2 : ℝ)) ^ (3 / 20 : ℝ) :=
        Real.rpow_le_rpow (by linarith) h (by norm_num)
    _ = (C 1 : ℝ) ^ (3 / 20 : ℝ) * Q ^ (39 / 40 : ℝ) := by
        rw [Real.mul_rpow w819175 hQp, ← Real.rpow_mul w307765]
        norm_num
    _ ≤ (C 1 : ℝ) * Q ^ (51 / 50 : ℝ) := by
        apply mul_le_mul
        · calc (C 1 : ℝ) ^ (3 / 20 : ℝ) ≤ (C 1 : ℝ) ^ (1 : ℝ) :=
                Real.rpow_le_rpow_of_exponent_le w821773 (by norm_num)
            _ = (C 1 : ℝ) := Real.rpow_one _
        · exact Real.rpow_le_rpow_of_exponent_le w146387 (by norm_num)
        · exact Real.rpow_nonneg w307765 _
        · exact w819175

end w387988
