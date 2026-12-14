module
public import P.M52263

@[expose] public section

namespace w387988.v622112

open w351061 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups Classical

variable {F : Type} [Field F] {W : WeierstrassCurve F} {p : ℕ} [Fact p.Prime] {L : Type} [Field L]
  [NumberField L]

theorem w389702 (f : Frame W p L)
    (w : HeightOneSpectrum (𝓞 L)) (hw : w698702 w (6 * p : L) = 0) (s : L ≃ₐ[ℚ] L) (a : F →+* L)
    (w462557 : 0 ≤ w698702 w (a (w420111 W)))
    (hs : ∀ x, w.valuation L x ≤ 1 → w.valuation L (s x - x) < 1) (k : Fin 3) {v : Fin 2 → ZMod p}
    (w573381 : v ≠ 0) :
    w.valuation L (f.ξ ((s : L →+* L).comp a) k (f.S s a *ᵥ v) - f.ξ a k v) < 1 := by
  have h := hs _ (w443866 f w hw a w462557 k w573381)
  rwa [f.w929870] at h

end w387988.v622112
