module

public import P.M46548

@[expose] public section

namespace w387988

open WeierstrassCurve

open Classical in
theorem w845545 : w468765 := by
  intro w081924 p _ W _
  have neg_mem (P) (hP : P ∈ w311478 W) : -P ∈ w311478 W := by
    by_contra h
    exact w081924 p W (-P) P h hP (by simpa using w863802 W)
  let H : AddSubgroup (W.baseChange ℚ_[p]).toAffine.Point :=
    { carrier := w311478 W
      zero_mem' := w863802 W
      add_mem' := fun {P Q} hP hQ ↦ by
        by_contra h
        exact w081924 p W _ _ h (neg_mem Q hQ) (by simpa using hP)
      neg_mem' := fun {P} hP ↦ neg_mem P hP }
  exact congrArg SetLike.coe (AddSubgroup.closure_eq H)

end w387988
