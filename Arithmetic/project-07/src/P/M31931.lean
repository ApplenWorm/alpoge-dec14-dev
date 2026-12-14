module
public import P.M42823
public import P.M70882

@[expose] public section

namespace w387988

open PowerSeries

theorem w777151 : w860729 := by
  intro A _ ι s a k e u hk hu
  rw [w794088, w717034]
  congr 1
  ext n
  simp only [map_sum, coeff_C_mul, w886807 (hk _) (hu _), coeff_mk,
    mul_neg, Finset.sum_neg_distrib, neg_inj]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> ring

end w387988
