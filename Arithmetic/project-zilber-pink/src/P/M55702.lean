import P.M20832

open scoped BigOperators
noncomputable section
namespace w439130.w906888.w735106
open MvPolynomial

theorem v878620 : w885836 := by
  intro ι s R R' _ _ σ w E U
  unfold w195741
  rw [map_sum]
  simp only [map_monomial, coeff_map]
  symm
  refine Finset.sum_subset (MvPolynomial.support_map_subset σ U) ?_
  intro a _ hna
  rw [mem_support_iff, coeff_map, not_not] at hna
  rw [hna, monomial_zero]

end w439130.w906888.w735106
