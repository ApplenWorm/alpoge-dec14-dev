module
public import P.M71264

@[expose] public section

namespace w387988

open WeierstrassCurve WeierstrassCurve.Affine

variable {K K' : Type} [Field K] [Field K'] [DecidableEq K] [DecidableEq K'] (f : K →+* K')
  {W : WeierstrassCurve K} {W' : WeierstrassCurve K'}

noncomputable def w565881 (h : W.map f = W') : W.toAffine.Point →+ W'.toAffine.Point := by
  subst h
  exact w639928 f

theorem w038762 (h : W.map f = W') {x y : K} (hxy : W.toAffine.Nonsingular x y) :
    ∃ h' : W'.toAffine.Nonsingular (f x) (f y), w565881 f h (.some x y hxy) = .some _ _ h' := by
  subst h
  exact ⟨_, rfl⟩

theorem w616696 (h : W.map f = W') : Function.Injective (w565881 f h) := by
  subst h
  exact w656117 f

end w387988
