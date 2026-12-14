module

public import P.M10332

@[expose] public section

namespace w387988

open WeierstrassCurve

theorem w994097 : w617619 := by
  classical
  intro F K K' _ _ _ _ _ W f p T
  have hc (x : K) : w526547 (W.baseChange K') (f x) = f (w526547 (W.baseChange K) x) := by
    simp [w526547, baseChange, map_ofNat]
  have hx (P : (W.baseChange K).toAffine.Point) :
      (Affine.Point.map (W' := W) f P).xRep 0 = f (P.xRep 0) := by
    cases P
    exacts [(map_one f).symm, rfl]
  have hk (k : ℕ) : w526547 (W.baseChange K') ((k • Affine.Point.map (W' := W) f T).xRep 0) =
      f (w526547 (W.baseChange K) ((k • T).xRep 0)) := by
    rw [← map_nsmul, hx, hc]
  have hΔ : (W.baseChange K').Δ = f (W.baseChange K).Δ := by simp [baseChange]
  simp only [w546650, map_div₀, map_pow, map_prod, hk, hΔ]

end w387988
