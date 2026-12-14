module

public import P.M82324

@[expose] public section

namespace w387988

open WeierstrassCurve

theorem w915929 : w380519 := by
  classical
  intro w428092 w098827 F _ _ W p T hp hT hstab
  have : IsGalois F (AlgebraicClosure F) := IsAlgClosure.isGalois F (AlgebraicClosure F)
  have hfix : ∀ σ : AlgebraicClosure F ≃ₐ[F] AlgebraicClosure F,
      σ (w546650 (W.baseChange (AlgebraicClosure F)) p T) =
        w546650 (W.baseChange (AlgebraicClosure F)) p T := by
    intro σ
    have w472461 : addOrderOf (w465311 W σ T) = p := by
      rw [addOrderOf_injective _ (Affine.Point.map_injective _) T, hT]
    exact (w428092 F _ _ W σ.toAlgHom p T).symm.trans (w098827 _ _ p _ _ hp hT w472461 (hstab σ))
  exact IntermediateField.mem_bot.mp ((InfiniteGalois.mem_bot_iff_fixed _).mpr hfix)

end w387988
