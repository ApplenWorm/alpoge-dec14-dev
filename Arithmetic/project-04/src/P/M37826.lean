module
public import P.M91373
public import P.M78254

@[expose] public section

namespace w387988

open WeierstrassCurve WeierstrassCurve.Affine

open scoped Classical in
noncomputable def w778996 (W : WeierstrassCurve ℂ) (L : PeriodPair) (z : ℂ) :
    W.toAffine.Point :=
  if h : z ∉ L.lattice ∧ W.toAffine.Nonsingular (w204964 W L z) (w342006 W L z) then
    .some _ _ h.2
  else 0

noncomputable def w535413 {K K' : Type} [Field K] [Field K'] (f : K →+* K')
    {W : WeierstrassCurve K} : W.toAffine.Point → (W.map f).toAffine.Point
  | 0 => 0
  | .some x y h => .some (f x) (f y) ((W.toAffine.map_nonsingular f.injective x y).2 h)

end w387988
