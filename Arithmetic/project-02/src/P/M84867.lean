import P.M06268
import P.M88948

namespace w630365

open CategoryTheory AlgebraicGeometry MonObj NumberField Height Module MvPolynomial w387988.w430892

def w864268.w874488.w798751 {F : w186652} {A : w864268 F} {r n : ℕ} (c : A.w874488 (r + 1)) (X : Set A.X.left)
    (law : Fin n → Fin (r + 1) → MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) F) : Prop :=
  ∀ (P Q : A.v294081 (algebraMap F v864631)) x y, Set.range P.left ⊆ X → Set.range Q.left ⊆ X → c.w806029 P x →
    c.w806029 Q y → (∃ j l, aeval (Sum.elim x y) (law j l) ≠ 0) ∧
      ∀ j l, aeval (Sum.elim x y) (law j l) ≠ 0 → c.w806029 (P * Q⁻¹) fun l => aeval (Sum.elim x y) (law j l)

def w765373 (a : ℕ → ℕ) (B : ℕ → ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (F : w186652) [NumberField F] (A : w864268 F) (r : ℕ) (c : A.w874488 (r + 1)) (X : Set A.X.left)
    (m n : ℕ) (σ : Fin m → MvPolynomial (Fin (r + 1)) F)
    (law : Fin n → Fin (r + 1) → MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) F), v178736 σ →
    (∀ y : Fin (r + 1) → v864631, y ≠ 0 →
      ((∀ i, aeval y (σ i) = 0) ↔ ∃ P, c.w806029 P y ∧ Set.range P.left ⊆ X)) → c.w798751 X law →
    m + n + r ≤ g → (∀ i, (σ i).totalDegree ≤ g) → (∀ j l, (law j l).totalDegree ≤ g) →
    ∀ (P : A.v294081 (algebraMap F v864631)) (z : Fin (r + 1) → F), c.w806029 P (fun l => z l) → Set.range P.left ⊆ X →
      (∃ H : Subgroup (A.v294081 (algebraMap F v864631)), Infinite H ∧ ∀ b ∈ H, Set.range (P * b).left ⊆ X) ∨
        logHeight z ≤ a g * (∑ i, w913095 (σ i) + ∑ j, ∑ l, w913095 (law j l)) +
          B g (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def w881658 : Prop :=
  ∀ (F : w186652) [NumberField F] (A : w864268 F) (r : ℕ) (c : A.w874488 (r + 1)) (X : Set A.X.left),
    IsClosed X → ∃ (m n : ℕ) (σ : Fin m → MvPolynomial (Fin (r + 1)) F)
      (law : Fin n → Fin (r + 1) → MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) F), v178736 σ ∧
      (∀ y : Fin (r + 1) → v864631, y ≠ 0 →
        ((∀ i, aeval y (σ i) = 0) ↔ ∃ P, c.w806029 P y ∧ Set.range P.left ⊆ X)) ∧ c.w798751 X law

end w630365
