module
public import P.M68782

public section

namespace w387988

open Polynomial

theorem w493576 : w933708 := by
  intro R K _ _ _ _ _ f hf
  obtain ⟨a, b, hab⟩ := hf
  obtain ⟨s, hs, hsa⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors R) a
  obtain ⟨t, ht, w802162⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors R) b
  refine ⟨C t * IsLocalization.integerNormalization (nonZeroDivisors R) a,
    C s * IsLocalization.integerNormalization (nonZeroDivisors R) b, s * t,
    mul_ne_zero (nonZeroDivisors.ne_zero hs) (nonZeroDivisors.ne_zero ht), ?_⟩
  apply map_injective (algebraMap R K) (IsFractionRing.injective R K)
  simp only [Polynomial.map_add, Polynomial.map_mul, map_C, hsa, w802162, ← derivative_map,
    Algebra.smul_def, Polynomial.algebraMap_apply, map_mul]
  linear_combination (C (algebraMap R K s) * C (algebraMap R K t)) * hab

end w387988
