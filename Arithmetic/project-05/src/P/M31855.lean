module
public import P.M77287
public import P.M50812

@[expose] public section

namespace w387988

open w351061 NumberField Height Module

private theorem w995114 (K F : Type) [Field K] [NumberField K] [Field F]
    [NumberField F] [Algebra K F] (z : K) :
    logHeight₁ (algebraMap K F z) = finrank K F * logHeight₁ z := by
  have w619250 : (fun i => algebraMap K F (![z, 1] i)) = ![algebraMap K F z, 1] := by
    funext i
    fin_cases i <;> simp
  rw [logHeight₁_eq_log_mulHeight₁, logHeight₁_eq_log_mulHeight₁, mulHeight₁_eq_mulHeight,
    mulHeight₁_eq_mulHeight, ← w619250, w439130.v447140.v804606.w659254, Real.log_pow]

theorem w450511 : w165859 := by
  intro K F _ _ _ _ _ z
  have _ : FiniteDimensional K F := Module.Finite.of_restrictScalars_finite ℚ K F
  have hk : (0 : ℝ) < finrank K F := Nat.cast_pos.mpr Module.finrank_pos
  rw [ht, ht, w995114, ← Module.finrank_mul_finrank ℚ K F]
  push_cast
  rw [mul_comm (finrank ℚ K : ℝ)]
  exact mul_div_mul_left _ _ hk.ne'

end w387988
