import P.M42694
import P.M85252

noncomputable section
namespace w439130.Flat.One
open w357961 w357961.w560388.w846893 MvPolynomial NumberField v896959 w439130.w906888
open w439130.w000119
open w439130.w000119.w851393 (w724118)
open w357961.w080701 (w702044)

open w154991 in
theorem w958271 : w154991 := by
  intro p _ r s l m k f P hr hk hP
  have hsum : ∑ N ∈ P.support.image (Finsupp.weight (w724118 p (w158898 2 (m + 1)))),
      weightedHomogeneousComponent (w724118 p (w158898 2 (m + 1))) N P = P := by
    conv_rhs => rw [← finsum_weightedHomogeneousComponent (w724118 p (w158898 2 (m + 1))) P]
    refine (finsum_eq_sum_of_support_subset _ fun N hN => ?_).symm
    by_contra w790653
    exact hN (weightedHomogeneousComponent_eq_zero_of_notMem _ P N w790653)
  rw [← hsum, w011663, map_sum, Finset.mul_sum]
  exact Submodule.sum_mem _ fun N _ => w143247 hr f hk _ N (w851393.w656437 _ _ _ _ _ _ _ _ _ _ N hP)
    (weightedHomogeneousComponent_isWeightedHomogeneous N P)

end w439130.Flat.One
