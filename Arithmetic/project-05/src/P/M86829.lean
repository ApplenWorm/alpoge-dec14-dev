module
public import P.M29757

public section

namespace w387988

theorem w744968 : w811112 := by
  intro hbound δ hδ
  obtain ⟨K, hK⟩ := hbound (4 * δ) (by positivity)
  set s : ℝ := 2 + 4 * δ with hs
  have hs0 : 0 < s := by positivity
  have hK1 : 0 < max K 1 := lt_max_of_lt_right one_pos
  refine ⟨max K 1 ^ (-(1 / s)), by positivity, fun a b ha hb w062432 => ?_⟩
  have hc : (1 : ℝ) ≤ ((a + b : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_of_lt (by omega)
  have w055743 : (0 : ℝ) ≤ b := by positivity
  have hle : ((a + b : ℕ) : ℝ) ≤ max K 1 * (b : ℝ) ^ s :=
    (hK a b ha hb w062432).trans (by gcongr; exact le_max_left _ _)
  have w354342 : (1 : ℝ) / 2 - δ ≤ 1 / s := (le_div_iff₀ hs0).2 (by rw [hs]; nlinarith)
  calc max K 1 ^ (-(1 / s)) * ((a + b : ℕ) : ℝ) ^ ((1 : ℝ) / 2 - δ)
      ≤ max K 1 ^ (-(1 / s)) * (max K 1 * (b : ℝ) ^ s) ^ (1 / s) := by
        gcongr
        exact (Real.rpow_le_rpow_of_exponent_le hc w354342).trans
          (Real.rpow_le_rpow (by positivity) hle (by positivity))
    _ = b := by
      rw [Real.mul_rpow hK1.le (by positivity), ← Real.rpow_mul w055743, mul_one_div_cancel hs0.ne',
        Real.rpow_one, ← mul_assoc, ← Real.rpow_add hK1, neg_add_cancel, Real.rpow_zero, one_mul]

end w387988
