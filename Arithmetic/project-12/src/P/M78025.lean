module
public import P.M18985

@[expose] public section

noncomputable section
namespace w439130.V.v756704
open NumberField IsDedekindDomain

theorem w441799 : w839990 := by
  intro F _ _ w
  refine ⟨NumberField.HeightOneSpectrum.one_lt_absNorm w.maximalIdeal, fun x hx => ?_⟩
  have w573381 : w.maximalIdeal.valuation F x ≠ 0 := (Valuation.ne_zero_iff _).2 hx
  refine ⟨-(WithZero.unzero w573381).toAdd, ?_⟩
  rw [neg_neg, ← FinitePlace.norm_embedding_eq, FinitePlace.norm_embedding',
    WithZeroMulInt.toNNReal_neg_apply _ w573381, NNReal.coe_zpow, NNReal.coe_natCast]

end w439130.V.v756704
