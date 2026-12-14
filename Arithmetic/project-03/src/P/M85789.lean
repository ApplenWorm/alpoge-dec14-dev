import P.M92422
import P.M00832

noncomputable section

open Module Filter IntermediateField
open scoped IntermediateField.algebraAdjoinAdjoin

namespace w439130.w705092.Field

theorem w300907 : v251379 := by
  intro k K _ _ _ _ φ hφ hfin
  have := w557687 hφ
  have hR := w364130 hφ
  have halg : Algebra.IsAlgebraic (Algebra.adjoin k {φ}) K :=
    (IsFractionRing.comap_isAlgebraic_iff (K := k⟮φ⟯)).2 inferInstance
  refine ⟨hR, ?_, fun f => ?_, w291274 φ, fun f hf => w964740 ?_ hf⟩
  · have := IsNoetherianRing.of_finite (Algebra.adjoin k {φ}) (integralClosure (Algebra.adjoin k {φ}) K)
    have := Ring.DimensionLEOne.integralClosure (Algebra.adjoin k {φ}) K
    have := integralClosure.isIntegrallyClosedOfFiniteExtension (R := Algebra.adjoin k {φ}) k⟮φ⟯ (L := K)
    exact {}
  · obtain ⟨c, hc, h⟩ := (halg.isAlgebraic f).exists_integral_multiple
    exact ⟨c, c.2, by simpa using hc, h⟩
  · rintro rfl
    exact hφ isAlgebraic_zero

end w439130.w705092.Field
