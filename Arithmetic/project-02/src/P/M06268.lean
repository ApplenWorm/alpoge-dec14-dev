import P.M64896

namespace w630365

open CategoryTheory AlgebraicGeometry MonObj NumberField Height Module

def w741157 : Prop :=
  ∀ (K : w186652) [NumberField K] (A : w864268 K) (X : Set A.X.left), IsClosed X →
    ∀ Γ : Subgroup (A.v294081 (algebraMap K v864631)), Γ.FG →
      ∃ s : Finset (A.v294081 (algebraMap K v864631) × Subgroup (A.v294081 (algebraMap K v864631))),
        ∀ P, (P ∈ Γ ∧ Set.range P.left ⊆ X) ↔ ∃ c ∈ s, c.1⁻¹ * P ∈ c.2

def w018953 : Prop :=
  ∀ (K : w186652) [NumberField K] (A : w864268 K) (m : ℕ) (c : A.w874488 m) (X : Set A.X.left), IsClosed X →
    ∃ B : ℕ → ℝ, ∀ (F : w186652) [NumberField F], K ≤ F →
      ∀ (P : A.v294081 (algebraMap K v864631)) (z : Fin m → F), c.w806029 P (fun l => z l) →
        Set.range P.left ⊆ X →
        (∃ H : Subgroup (A.v294081 (algebraMap K v864631)), Infinite H ∧ ∀ b ∈ H, Set.range (P * b).left ⊆ X) ∨
          logHeight z ≤ B (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

end w630365
