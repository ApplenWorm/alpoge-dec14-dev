module
public import Mathlib

@[expose] public section

namespace w439130.w611278.v276569

def w486266 : Prop :=
  ∀ (k A : Type) [Field k] [Infinite k] [CommRing A] [Algebra k A] (𝒜 : ℤ → Submodule k A)
    [GradedAlgebra 𝒜] (S : Subalgebra k A),
    (∀ x ∈ S, ∀ i, (DirectSum.decompose 𝒜 x i : A) ∈ S) →
    ∀ x : A, IsIntegral S x → ∀ i, IsIntegral S (DirectSum.decompose 𝒜 x i : A)

def w392984 : Prop :=
  ∀ (k A : Type) [Field k] [CommRing A] [IsDomain A] [Algebra k A] (𝒜 : ℤ → Submodule k A)
    [GradedAlgebra 𝒜], (∀ i, ∀ x ∈ 𝒜 i, x ≠ 0 → IsUnit x) → (∃ u ∈ 𝒜 1, u ≠ 0) →
    IsIntegrallyClosed A

def w278679 : Prop :=
  ∀ (k A : Type) [Field k] [Infinite k] [CommRing A] [IsDomain A] [Algebra k A]
    (𝒜 : ℤ → Submodule k A) [GradedAlgebra 𝒜], (∀ i, ∀ x ∈ 𝒜 i, x ≠ 0 → IsUnit x) →
    (∃ u ∈ 𝒜 1, u ≠ 0) →
    IsIntegrallyClosed A ∧ ∀ S : Subalgebra k A,
      (∀ x ∈ S, ∀ i, (DirectSum.decompose 𝒜 x i : A) ∈ S) →
        ∀ x : A, IsIntegral S x → ∀ i, IsIntegral S (DirectSum.decompose 𝒜 x i : A)

theorem w664685 (h₁ : w486266)
    (h₂ : w392984) : w278679 := by
  intro k A _ _ _ _ _ 𝒜 _ hu h1
  exact ⟨h₂ k A 𝒜 hu h1, fun S hS => h₁ k A 𝒜 S hS⟩

end w439130.w611278.v276569
