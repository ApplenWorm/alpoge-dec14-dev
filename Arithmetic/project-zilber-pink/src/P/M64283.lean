import P.M21339

set_option autoImplicit false
namespace w581521.w260135
def w710689 : Prop := Lie.w142417 fun {𝔤 _ _ H _} b => ∀ 𝔲 : LieSubalgebra ℂ 𝔤, Lie.Is b.A CartanMatrix.E₆ ∨ Lie.Is b.A CartanMatrix.E₇ →
  Lie.v035323 H 𝔲 → LieAlgebra.IsSimple ℂ 𝔲 → (∃ μ ∈ Lie.v259673 b 𝔲, μ ≠ 0) → ¬ H ≤ 𝔲.normalizer →
    4 ≤ Module.finrank ℂ (LieModule.maxTrivSubmodule ℂ 𝔲 𝔤)
end w581521.w260135
