import P.M38506

namespace w630365

open CategoryTheory AlgebraicGeometry MonObj NumberField Height Module

def w802884 (α : ℕ → ℕ) : Prop :=
  ∀ (K : w186652) [NumberField K] (A : w864268 K) (r : ℕ) (c : A.w874488 (r + 1)) (X : Set A.X.left), IsClosed X →
    ∃ (g : ℕ) (𝓗 : ℕ → Finset (Subgroup (A.v294081 (algebraMap K v864631)))), ∀ (F : w186652) [NumberField F], K ≤ F →
      ∀ (P : A.v294081 (algebraMap K v864631)) (n : ℕ) (z : Fin (r + 1) → F), Set.range P.left ⊆ X → n ≠ 0 →
        c.w806029 (P ^ n) (fun l => z l) → ∃ H ∈ 𝓗 (finrank ℚ F), ∃ (Q : A.v294081 (algebraMap K v864631))
          (F' : w186652) (_ : NumberField F') (y : Fin (r + 1) → F'), F ≤ F' ∧ c.w806029 Q (fun l => y l) ∧
          Q⁻¹ * P ∈ H ∧ (∀ b ∈ H, Set.range (Q * b).left ⊆ X) ∧ finrank ℚ F' ≤ α (g + finrank ℚ F) * finrank ℚ F ∧
          logHeight y ≤ α (g + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

namespace w167906

def w636884 (α : ℕ → ℕ) (β : ℕ → ℕ → ℕ) : Prop :=
  ∀ (K : w186652) [NumberField K] (G : w167906 K), ∃ (m : ℕ) (c : G.w874488 m),
    ∀ X : Set G.X.left, IsClosed X → ∃ (g : ℕ) (𝓗 : Finset (Subgroup G.v294081)), ∀ (F : w186652) [NumberField F], K ≤ F →
      ∀ (P : G.v294081) (z : Fin m → F), c.w806029 P (fun l => z l) → Set.range P.left ⊆ X →
        ∃ H ∈ 𝓗, ∃ (Q : G.v294081) (F' : w186652) (_ : NumberField F') (y : Fin m → F'), F ≤ F' ∧
          c.w806029 Q (fun l => y l) ∧ Q⁻¹ * P ∈ H ∧ (∀ b ∈ H, Set.range (Q * b).left ⊆ X) ∧
          finrank ℚ F' ≤ α g * finrank ℚ F ∧
          logHeight y ≤ α g * c.w743146 z + β g (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

end w167906
end w630365
