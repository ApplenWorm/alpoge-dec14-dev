module
public import P.M38663

@[expose] public section

namespace w439130.w611278

open NumberField Module

theorem w556507 : w316339 := by
  intro F L _ _ _ _ _
  have w125541 :=
    NumberField.natAbs_discr_eq_absNorm_differentIdeal_mul_natAbs_discr_pow F (𝓞 F) L (𝓞 L)
  have hn : 0 < finrank F L := Module.finrank_pos
  have w418463 : 0 < finrank ℚ F := Module.finrank_pos
  have hN : 0 < Ideal.absNorm (differentIdeal (𝓞 F) (𝓞 L)) :=
    Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr (differentIdeal_ne_bot))
  have hDF : 0 < |(discr F : ℝ)| := abs_pos.mpr (by exact_mod_cast discr_ne_zero F)
  have w862032 : finrank ℚ L = finrank ℚ F * finrank F L := (Module.finrank_mul_finrank ℚ F L).symm
  have w653175 : |(discr L : ℝ)| =
      (Ideal.absNorm (differentIdeal (𝓞 F) (𝓞 L)) : ℝ) * |(discr F : ℝ)| ^ finrank F L := by
    rw [← Int.cast_abs, ← Int.cast_abs, Int.abs_eq_natAbs, Int.abs_eq_natAbs, w125541]
    push_cast
    ring
  have w341834 : Real.log |(discr L : ℝ)| = Real.log (Ideal.absNorm (differentIdeal (𝓞 F) (𝓞 L)))
      + finrank F L * Real.log |(discr F : ℝ)| := by
    rw [w653175, Real.log_mul (by positivity) (by positivity), Real.log_pow]
  have w587115 : 0 ≤ Real.log (Ideal.absNorm (differentIdeal (𝓞 F) (𝓞 L))) :=
    Real.log_natCast_nonneg _
  have w310489 : (0 : ℝ) < finrank ℚ F := by exact_mod_cast w418463
  have hn' : (0 : ℝ) < finrank F L := by exact_mod_cast hn
  rw [w341834, w862032]
  push_cast
  rw [div_le_div_iff₀ w310489 (mul_pos w310489 hn')]
  nlinarith [mul_nonneg w587115 w310489.le]

end w439130.w611278
