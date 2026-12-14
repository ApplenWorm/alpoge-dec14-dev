module
public import Mathlib.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Basic
public import Mathlib.NumberTheory.EllipticDivisibilitySequence

@[expose] public section

namespace w387988

open WeierstrassCurve Polynomial
open scoped Classical

def w404464 : Prop :=
  ∀ (R : Type) [CommRing R] (b c d : R), IsEllipticSequence (normEDS b c d)

def w328730 : Prop :=
  ∀ (K : Type) [Field K] (W : WeierstrassCurve K) (x y : K) (h : W.toAffine.Nonsingular x y)
    (n : ℤ), (n • Affine.Point.some x y h = 0 ↔ (W.ΨSq n).eval x = 0) ∧
      ((W.ΨSq n).eval x ≠ 0 →
        (n • Affine.Point.some x y h).xRep 0 = (W.Φ n).eval x / (W.ΨSq n).eval x)

def w451762 : Prop := w404464 → w328730

end w387988
