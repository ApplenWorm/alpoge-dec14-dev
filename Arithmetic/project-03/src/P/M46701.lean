module
public import P.M87218

@[expose] public section

namespace w439130.w611278.w141474

def w322335 : Prop :=
  ∃ (F : w558219 ℤ (RatFunc ℚ) 0) (i : F.Open) (E : Fin 0 → F.w400530),
    F.den i * F.minor E = 1 ∧ ∀ (k : Type) [Field k], Nonempty (F.v760493 k)

def w276500 : Prop := v100749.w943614 → w322335

end w439130.w611278.w141474
