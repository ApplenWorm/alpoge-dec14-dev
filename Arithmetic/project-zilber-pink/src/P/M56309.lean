import Mathlib
import P.M19957
import P.M43182

namespace v648205

namespace w507089

namespace w836705

namespace v349236

open scoped TensorProduct

variable {K M F : Type*} [Field K] [Field M] [Field F] [Algebra K M] [Algebra K F]

theorem w709322 [FiniteDimensional K M] [IsGalois K M] (y : M) :
    w225675 K M F (1 ⊗ₜ[K] y) = algebraMap F (F ⊗[K] M) (algebraMap K F (Algebra.norm K y)) := by
  classical
  have h1 : ∀ τ : M ≃ₐ[K] M, v089970 K M F τ (1 ⊗ₜ[K] y) =
      Algebra.TensorProduct.includeRight (R := K) (A := F) (τ y) := by
    intro τ
    simp [v089970, Algebra.TensorProduct.includeRight_apply]
  unfold w225675
  rw [Finset.prod_congr rfl (fun τ _ => h1 τ), ← map_prod,
    ← Algebra.norm_eq_prod_automorphisms, AlgHom.commutes,
    IsScalarTower.algebraMap_apply K F (F ⊗[K] M)]

end v349236

end w836705

end w507089

end v648205
