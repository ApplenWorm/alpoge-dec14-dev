module

public import P.M78254

@[expose] public section

namespace w387988

open WeierstrassCurve

theorem w000652 : w996680 := by
  intro hP hD W L z w hz hw w713276
  have hx : w204964 W L z ≠ w204964 W L w := by simpa [w204964] using w713276
  have hsub : L.weierstrassP z - L.weierstrassP w ≠ 0 := sub_ne_zero.2 w713276
  have w784412 : W.toAffine.slope (w204964 W L z) (w204964 W L w) (w342006 W L z)
      (w342006 W L w) = (w492619 L z w - W.a₁) / 2 := by
    have hdx : w204964 W L z - w204964 W L w = L.weierstrassP z - L.weierstrassP w := by
      simp only [w204964]
      ring
    have hdy : w342006 W L z - w342006 W L w = (L.derivWeierstrassP z - L.derivWeierstrassP w -
        W.a₁ * (L.weierstrassP z - L.weierstrassP w)) / 2 := by
      simp only [w342006, w204964]
      ring
    rw [Affine.slope_of_X_ne hx, w492619, hdx, hdy]
    field_simp
  rw [w784412]
  constructor
  · simp only [w204964, Affine.addX, hP L z w hz hw w713276, b₂]
    ring
  · simp only [w204964, w342006, Affine.addY, Affine.negY, Affine.negAddY, Affine.addX,
      hD L z w hz hw w713276, hP L z w hz hw w713276, b₂]
    ring

end w387988
