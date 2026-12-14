module
public import P.M41487

@[expose] public section

namespace w387988.w206840

open w351061

private theorem w080727 (F : Type) [Field F] [NumberField F] (q : ℚ) :
    ht (q : F) = Real.log (Height.mulHeight₁ q) := by
  rw [← eq_ratCast (algebraMap ℚ F) q, w428660, ht, Module.finrank_self, Nat.cast_one,
    div_one, Height.logHeight₁_eq_log_mulHeight₁]

theorem w326930 : w379277 := by
  intro F _ _ q g
  have hpos : 0 < Height.mulHeight₁ q := zero_lt_one.trans_le (Height.one_le_mulHeight₁ q)
  rw [w080727]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · exact (Real.log_le_log hpos (w684569.w792628.mp h)).trans
      (Real.log_le_self (Nat.cast_nonneg g))
  · rw [w684569.w792628, Nat.cast_pow, Nat.cast_ofNat]
    rw [Real.log_le_iff_le_exp hpos] at h
    refine h.trans ?_
    rw [← Real.exp_one_pow]
    exact pow_le_pow_left₀ (Real.exp_pos 1).le (Real.exp_one_lt_d9.le.trans (by norm_num)) g

end w387988.w206840
