import P.M06268
import P.M53349

namespace w630365

open CategoryTheory AlgebraicGeometry MonObj NumberField Height Module MvPolynomial w387988.w607049

def w849153 : Prop :=
  ∀ (K : w186652) [NumberField K] (A : w864268 K) (r : ℕ) (c : A.w874488 (r + 1))
    (s : MvPolynomial (Fin (r + 1)) K) (e : ℕ), s.IsHomogeneous e → (∃ P y, c.w806029 P y ∧ aeval y s ≠ 0) →
    (∀ (f : MvPolynomial (Fin (r + 1)) K) (m : ℕ), f.IsHomogeneous m →
      (∀ P y, c.w806029 P y → aeval y s = 0 → aeval y f = 0) → ∀ j, ∃ t : MvPolynomial (Fin (r + 1)) K,
        ∀ P y, c.w806029 P y → y j = 1 → aeval y f = aeval y (s * t)) →
    ∀ ε > (0 : ℝ), ∃ (Z : Set A.X.left) (B : ℕ → ℝ), IsClosed Z ∧ Z ≠ Set.univ ∧ ∀ (F : w186652) [NumberField F] (h : K ≤ F)
      (P : A.v294081 (algebraMap K v864631)) (z : Fin (r + 1) → F), c.w806029 P (fun l => z l) →
      (∃ H : Subgroup (A.v294081 (algebraMap K v864631)), Infinite H ∧ ∀ b ∈ H, Set.range (P * b).left ⊆ Z) ∨
        (e - ε) * logHeight z ≤ w166684 z (eval₂ (IntermediateField.inclusion h : K →+* F) z s) e +
          B (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def w600196 : Prop :=
  ∀ (K : w186652) [NumberField K] (A : w864268 K) (r : ℕ) (c : A.w874488 (r + 1)) (n : ℕ)
    (σ : Fin n → MvPolynomial (Fin (r + 1)) K) (e : ℕ), (∀ i, (σ i).IsHomogeneous e) → ∀ W : Set A.X.left, IsClosed W →
    (∀ P y, c.w806029 P y → (∀ i, aeval y (σ i) = 0) → Set.range P.left ⊆ W) →
    (∀ Y ⊆ W, IsClosed Y → IsIrreducible Y → ∃ Y', IsClosed Y' ∧ IsIrreducible Y' ∧ Y ⊂ Y' ∧ Y' ≠ Set.univ) →
    ∀ ε > (0 : ℝ), ∃ (Z : Set A.X.left) (B : ℕ → ℝ), IsClosed Z ∧ Z ≠ Set.univ ∧ ∀ (F : w186652) [NumberField F] (h : K ≤ F)
      (P : A.v294081 (algebraMap K v864631)) (z : Fin (r + 1) → F), c.w806029 P (fun l => z l) →
      (∃ H : Subgroup (A.v294081 (algebraMap K v864631)), Infinite H ∧ ∀ b ∈ H, Set.range (P * b).left ⊆ Z) ∨
        (e - ε) * logHeight z ≤ logHeight (fun i => eval₂ (IntermediateField.inclusion h : K →+* F) z (σ i)) +
          B (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

end w630365
