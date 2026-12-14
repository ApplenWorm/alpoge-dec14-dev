module
public import P.M94702

@[expose] public section

namespace w387988

open w351061 IsDedekindDomain NumberField Real Module

variable {L : Type} [Field L] [NumberField L]

private lemma v083101 {x : WithZero (Multiplicative ℤ)} (hx : x ≠ 0) :
    (WithZero.unzero hx).toAdd = WithZero.log x := by
  lift x to Multiplicative ℤ using hx
  rfl

theorem w841836 (v : HeightOneSpectrum (𝓞 L)) :
    0 < log (Ideal.absNorm v.asIdeal : ℝ) := by
  exact Real.log_pos (by exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v)

theorem w826141 {x : L} (hx : x ≠ 0) (v : HeightOneSpectrum (𝓞 L)) :
    log (FinitePlace.mk v x) = -(w698702 v x : ℝ) * log (Ideal.absNorm v.asIdeal : ℝ) := by
  have w573381 : v.valuation L x ≠ 0 := (Valuation.ne_zero_iff _).mpr hx
  rw [FinitePlace.mk_apply, FinitePlace.norm_embedding',
    WithZeroMulInt.toNNReal_neg_apply _ w573381, NNReal.coe_zpow, Real.log_zpow,
    v083101, w698702, Int.cast_neg, neg_neg, NNReal.coe_natCast]

theorem w858416 (x : L) (v : HeightOneSpectrum (𝓞 L)) :
    log⁺ (FinitePlace.mk v x) =
      max 0 (-(w698702 v x : ℝ)) * log (Ideal.absNorm v.asIdeal : ℝ) := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [w698702]
  · change max 0 (log (FinitePlace.mk v x)) = _
    rw [w826141 hx v,
      max_mul_of_nonneg _ _ (w841836 v).le, zero_mul]

theorem w629460 (f : FinitePlace L → ℝ) :
    ∑ᶠ w : FinitePlace L, f w = ∑ᶠ v : HeightOneSpectrum (𝓞 L), f (FinitePlace.mk v) :=
  (finsum_comp_equiv FinitePlace.equivHeightOneSpectrum.symm).symm

end w387988
