import P.M06268
import P.M89142

namespace w630365

open CategoryTheory AlgebraicGeometry MonObj NumberField w387988.w430892 MvPolynomial

def w351732 : Prop :=
  ∀ (K : w186652) (A : w864268 K) (r : ℕ) (c : A.w874488 (r + 1)),
    ∃ (n : ℕ) (ρ : Fin n → MvPolynomial (Fin (r + 1)) K) (T : w424533 ρ)
      (e : Additive (A.v294081 (algebraMap K v864631)) ≃+ T.w300491 v864631), v178736 ρ ∧ (∀ j, T.w449565 j) ∧
      ∀ P y, T.v753664 (e (.ofMul P)) y ↔ c.w806029 P y

def w675249 : Prop :=
  ∀ (K : w186652) (A : w864268 K) (r : ℕ) (c : A.w874488 (r + 1)) (X : Set A.X.left), IsClosed X →
    ∃ (n : ℕ) (σ : Fin n → MvPolynomial (Fin (r + 1)) K), v178736 σ ∧
      ∀ P y, c.w806029 P y → (Set.range P.left ⊆ X ↔ ∀ i, aeval y (σ i) = 0)

def w273253 : Prop := ∀ (K : w186652) [NumberField K] (A : w864268 K), ∃ m, Nonempty (A.w874488 m)

def w730248 : Prop :=
  w273253 → w351732 → w675249 → v897773 → w808848 → w741157

def w827606 : Prop := w351732 → w675249 → v897773 → w568470 → w018953

end w630365
