import P.M38506
import P.M56513
import P.M24910

namespace w630365.w167906

open CategoryTheory AlgebraicGeometry MonObj NumberField w387988.w430892 MvPolynomial

def w651946 : Prop :=
  ∀ (K : w186652) [NumberField K] (G : w167906 K), ∃ (r n : ℕ) (ρ : Fin n → MvPolynomial (Fin (r + 1)) K)
    (T : w424533 ρ) (X : w436414 T G.t) (ψ : ∀ (R : Type) [CommRing R] [Algebra K R],
      X.w300491 R ≃+ Additive (Over.mk (w756521 (algebraMap K R)) ⟶ G.X)), v178736 ρ ∧ (∀ j, T.w449565 j) ∧
      ∀ (R S : Type) [CommRing R] [Algebra K R] [CommRing S] [Algebra K S] (f : R →ₐ[K] S) (P : X.w300491 R),
        (ψ S (X.map f P)).toMul.left = w756521 (f : R →+* S) ≫ (ψ R P).toMul.left

def w932056 : Prop := w273253 → w651946

def w140342 : Prop :=
  ∀ (K : w186652) (G : w167906 K) (r : ℕ) (κ : Type) (ρ : κ → MvPolynomial (Fin (r + 1)) K)
    (T : w424533 ρ) (ψ : ∀ (R : Type) [CommRing R] [Algebra K R],
      T.w300491 R ≃+ Additive (Over.mk (w756521 (algebraMap K R)) ⟶ G.X)),
    (∀ (R S : Type) [CommRing R] [Algebra K R] [CommRing S] [Algebra K S] (f : R →ₐ[K] S) (P : T.w300491 R),
      (ψ S (T.map f P)).toMul.left = w756521 (f : R →+* S) ≫ (ψ R P).toMul.left) →
    (∃ c : G.w874488 (r + 1), (∀ o, c.w449565 o ↔ T.w449565 o) ∧
      ∀ P y, T.v753664 P y ↔ c.w806029 (ψ v864631 P).toMul y) ∧
    ∀ X : Set G.X.left, IsClosed X → ∃ (n : ℕ) (σ : Fin n → MvPolynomial (Fin (r + 1)) K), v178736 σ ∧
      ∀ P y, T.v753664 P y → (Set.range (ψ v864631 P).toMul.left ⊆ X ↔ ∀ i, aeval y (σ i) = 0)

def w147984 : Prop := w651946 → w899719 → w290001 → w140342 → w569563

def w827606 : Prop := w569563 → w568470 → w018953

def w730248 : Prop := w569563 → w387988.w430892.w741157 → w741157

end w630365.w167906
