module
public import P.M81398
import P.M49247
import P.M79526
import P.M95705
import P.M47446

@[expose] public section

namespace w387988.v622112

open w351061 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix Polynomial
open scoped MatrixGroups Classical NNReal

theorem w232199 (L : PeriodPair) {z t : ℂ} (hz : z ∉ L.lattice)
    (ht : t ∉ L.lattice) (w713276 : L.weierstrassP z ≠ L.weierstrassP t) :
    L.weierstrassP (z - t) - L.weierstrassP t =
      (4 * L.weierstrassP t ^ 3 - L.g₂ * L.weierstrassP t - L.g₃) /
          (2 * (L.weierstrassP z - L.weierstrassP t) ^ 2) +
        (12 * L.weierstrassP t ^ 2 - L.g₂) / (4 * (L.weierstrassP z - L.weierstrassP t)) +
        L.derivWeierstrassP z * L.derivWeierstrassP t /
          (2 * (L.weierstrassP z - L.weierstrassP t) ^ 2) := by
  have hmt : -t ∉ L.lattice := fun h => ht (by simpa using neg_mem h)
  have hne' : L.weierstrassP z ≠ L.weierstrassP (-t) := by rwa [PeriodPair.weierstrassP_neg]
  have w081924 := w857125 w532041 w597493
    w889080 L z (-t) hz hmt hne'
  rw [← sub_eq_add_neg] at w081924
  rw [w081924, w492619, PeriodPair.weierstrassP_neg, PeriodPair.derivWeierstrassP_neg]
  have hd : L.weierstrassP z - L.weierstrassP t ≠ 0 := sub_ne_zero.mpr w713276
  have hz2 := L.derivWeierstrassP_sq z hz
  have w342257 := L.derivWeierstrassP_sq t ht
  field_simp
  linear_combination (2 : ℂ) * (hz2 + w342257)

end w387988.v622112
