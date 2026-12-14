module
public import P.M66912

@[expose] public section

namespace w387988

open w351061 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

theorem w215793 {L : Type} [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L))
    (x : L) (hx : x ≠ 0) :
    (WithZeroMulInt.toNNReal (e := 2) two_ne_zero (w.valuation L x) : ℝ) = (2 : ℝ) ^ (-w698702 w x) := by
  have h0 : w.valuation L x ≠ 0 := (Valuation.ne_zero_iff _).2 hx
  rw [WithZeroMulInt.toNNReal_neg_apply _ h0]
  unfold w698702
  rw [neg_neg]
  generalize w.valuation L x = v at h0 ⊢
  obtain ⟨a, rfl⟩ := WithZero.ne_zero_iff_exists.1 h0
  simp only [WithZero.unzero_coe, NNReal.coe_zpow, NNReal.coe_ofNat]
  rfl

end w387988
