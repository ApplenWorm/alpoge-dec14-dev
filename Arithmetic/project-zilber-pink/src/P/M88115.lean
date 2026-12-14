import P.M21339

set_option autoImplicit false
namespace w581521.w260135
def w672629 : Prop := Lie.w142417 fun {𝔤 _ _ H _} b => ∀ 𝔲 : LieSubalgebra ℂ 𝔤, Lie.Is b.A CartanMatrix.E₆ ∨ Lie.Is b.A CartanMatrix.E₇ →
  Lie.v035323 H 𝔲 → LieAlgebra.IsSimple ℂ 𝔲 → (∃ μ ∈ Lie.v259673 b 𝔲, μ ≠ 0) → H ≤ 𝔲.normalizer →
    (∀ N W : Submodule ℂ 𝔤, (∀ z : 𝔤, (∀ x ∈ 𝔲, ⁅x, z⁆ = 0) → ∀ a ∈ N, ⁅z, a⁆ ∈ N) →
      (∀ a ∈ N, ∀ z ∈ H, z ≠ 0 → (∀ x ∈ 𝔲, ⁅x, z⁆ = 0) → ⁅z, a⁆ = 0 → a ∈ W) → N ≤ W) ∨
    ∃ ν ∈ H, Lie.v062926 ν = ⊤ ∧ Lie.v062926 ((2 : ℂ)⁻¹ • ν) = 𝔲.toSubmodule ⊔ (LieModule.maxTrivSubmodule ℂ 𝔲 𝔤).toSubmodule
def w280151 : Prop := Lie.w142417 fun {𝔤 _ _ H _} b => Lie.Is b.A CartanMatrix.E₆ ∨ Lie.Is b.A CartanMatrix.E₇ →
  ∀ x ∈ H, ∀ y ∈ H, LieAlgebra.ad ℂ 𝔤 x ^ 3 = LieAlgebra.ad ℂ 𝔤 x → LieAlgebra.ad ℂ 𝔤 y ^ 3 = LieAlgebra.ad ℂ 𝔤 y →
    killingForm ℂ 𝔤 x y = 0 → x = 0 ∨ y = 0
end w581521.w260135
