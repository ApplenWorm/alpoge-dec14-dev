module
public import P.M55297

@[expose] public section

noncomputable section
namespace w439130.v262029.w988133.v625783
open Polynomial

namespace w535821

theorem w558423 {d : ℕ} (c : ℚ) (u u' : Fin d → ℚ) :
    (∑ i, C ((c • u + u') i) * X ^ (i : ℕ)) =
      c • (∑ i, C (u i) * X ^ (i : ℕ)) + ∑ i, C (u' i) * X ^ (i : ℕ) := by
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, C_add, C_mul, add_mul, Finset.sum_add_distrib,
    Finset.smul_sum, smul_eq_C_mul, mul_assoc]

end w535821

theorem w886534 : w535821 := by
  intro F _ _ d x₀ c u u'
  simp only [w439130.One.v739766]
  rw [w535821.w558423, map_add, map_smul, map_add, map_smul, Algebra.smul_def, eq_ratCast]
  ring

end w439130.v262029.w988133.v625783
