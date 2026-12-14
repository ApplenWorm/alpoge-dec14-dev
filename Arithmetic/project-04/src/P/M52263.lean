module
public import P.M98314
public import P.M21746

@[expose] public section

namespace w387988.v622112

open w351061 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

variable {F : Type} [Field F] {W : WeierstrassCurve F} {p : ℕ} [Fact p.Prime] {L : Type} [Field L]
  [NumberField L]

theorem w443866 (f : Frame W p L) (w : HeightOneSpectrum (𝓞 L))
    (hw : w698702 w (6 * p : L) = 0) (a : F →+* L) (w462557 : 0 ≤ w698702 w (a (w420111 W))) (k : Fin 3)
    {v : Fin 2 → ZMod p} (w573381 : v ≠ 0) : w.valuation L (f.ξ a k v) ≤ 1 := by
  have hj : w.valuation L (a (w420111 W)) ≤ 1 := by
    unfold w698702 at w462557
    by_cases h0 : w.valuation L (a (w420111 W)) = 0
    · rw [h0]
      exact zero_le_one
    · rw [neg_nonneg, WithZero.log_le_iff_le_exp h0, WithZero.exp_zero] at w462557
      exact w462557
  exact w654559 f.root hw (f.invariant a) hj (f.w766872 a) k w573381

end w387988.v622112
