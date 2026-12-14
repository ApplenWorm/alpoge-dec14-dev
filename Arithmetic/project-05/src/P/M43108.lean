module
public import P.M61266
public import P.M02737
public import P.M20053

@[expose] public section

namespace w387988

theorem w710251 (h : w490240) : w620837 :=
  fun κ C hN ↦ h κ C hN w031834

theorem w702323 (h : w490240)
    (hP : w487405) : w774989 :=
  fun κ C hN ↦ hP _ _ (w710251 h κ C hN)

theorem w862110 (h : w490240)
    (hP : w962324) : w712645 :=
  fun κ C hN ↦ hP _ _ (w710251 h κ C hN)

theorem w446128 (h : w546774)
    (hM : w045040) : w005973 :=
  fun M₁ hB ↦ hM _ (h M₁ hB)

end w387988
