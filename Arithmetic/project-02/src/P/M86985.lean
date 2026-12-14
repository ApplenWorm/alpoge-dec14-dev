import P.M38506

namespace w630365

open CategoryTheory AlgebraicGeometry MonObj NumberField

def w804523 : Prop :=
  ∀ (K : w186652) [NumberField K] (A : w864268 K) (X : Set A.X.left), IsClosed X →
    ∀ Γ Γ₀ : Subgroup (A.v294081 (algebraMap K v864631)), Γ₀.FG → (∀ Q ∈ Γ, ∃ n : ℕ, n ≠ 0 ∧ Q ^ n ∈ Γ₀) →
      ∃ s : Finset (A.v294081 (algebraMap K v864631) × Subgroup (A.v294081 (algebraMap K v864631))),
        ∀ P, (P ∈ Γ ∧ Set.range P.left ⊆ X) ↔ ∃ c ∈ s, c.1⁻¹ * P ∈ c.2

namespace w167906

def w804523 : Prop :=
  ∀ (K : w186652) [NumberField K] (G : w167906 K) (X : Set G.X.left), IsClosed X →
    ∀ Γ Γ₀ : Subgroup G.v294081, Γ₀.FG → (∀ Q ∈ Γ, ∃ n : ℕ, n ≠ 0 ∧ Q ^ n ∈ Γ₀) →
      ∃ s : Finset (G.v294081 × Subgroup G.v294081), ∀ P, (P ∈ Γ ∧ Set.range P.left ⊆ X) ↔ ∃ c ∈ s, c.1⁻¹ * P ∈ c.2

def w828744 : Prop :=
  ∀ (K : w186652) [NumberField K] (G : w167906 K) (X : Set G.X.left), IsClosed X →
    ∃ s : Finset (G.v294081 × Subgroup G.v294081),
      ∀ P, (IsOfFinOrder P ∧ Set.range P.left ⊆ X) ↔ ∃ c ∈ s, c.1⁻¹ * P ∈ c.2

end w167906
end w630365
