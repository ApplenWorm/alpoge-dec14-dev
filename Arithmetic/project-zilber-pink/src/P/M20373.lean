import P.M63912

set_option autoImplicit false
noncomputable section
namespace w581521.w260135

def w861002 : Prop := ∀ (𝔲 : Type) [LieRing 𝔲] [LieAlgebra ℂ 𝔲] [FiniteDimensional ℂ 𝔲] [LieAlgebra.IsKilling ℂ 𝔲]
  (𝔥 : LieSubalgebra ℂ 𝔲) 𝓜, w007618 𝔥 𝓜 → LieAlgebra.IsKilling ℂ 𝔥 ∧ (∀ t : 𝔲 →ₗ⁅ℂ⁆ 𝔲, (∀ x ∈ 𝔥, t x = x) → ∀ x, t x = x) ∧
    ∀ (𝔳 : Type) [LieRing 𝔳] [LieAlgebra ℂ 𝔳] (π : 𝔲 →ₗ⁅ℂ⁆ 𝔳), Function.Surjective π → w007618 (𝔥.map π) (π '' 𝓜)
def w924549 : Prop := Lie.w142417 fun {𝔤 _ _ H _} _ => ∀ (𝔲 : LieSubalgebra ℂ 𝔤) (𝔥 : LieSubalgebra ℂ 𝔲) 𝓜,
  LieAlgebra.IsKilling ℂ 𝔲 → w007618 𝔥 𝓜 → Lie.v035323 H 𝔲 → Lie.v035323 H (𝔥.map 𝔲.incl) →
  (∀ μ ∈ 𝓜, μ.1 ∈ H ∧ LieAlgebra.ad ℂ 𝔤 μ.1 ^ 3 = LieAlgebra.ad ℂ 𝔤 μ.1) →
  (∀ I : LieIdeal ℂ 𝔲, (∀ x ∈ I, x ∈ 𝔥) → I = ⊥) →
  (∀ z ∈ H, z ≠ 0 → (∀ x ∈ 𝔲, ⁅x, z⁆ = 0) → ∀ a : 𝔤, ⁅z, a⁆ = 0 → (∀ x ∈ 𝔥, ⁅x.1, a⁆ = 0) → ∀ x ∈ 𝔲, ⁅x, a⁆ = 0) →
  4 ≤ Module.finrank ℂ (LieModule.maxTrivSubmodule ℂ 𝔲 𝔤) ∨ ∀ a : 𝔤, (∀ x ∈ 𝔥, ⁅x.1, a⁆ = 0) → ∀ x ∈ 𝔲, ⁅x, a⁆ = 0
def w831905 : Prop := w006683 → w861002 → Lie.w318776 → Lie.w832049 → Lie.v824674 → w924549
def w068407 : Prop := w102575 → w924549 → w693383

end w581521.w260135
