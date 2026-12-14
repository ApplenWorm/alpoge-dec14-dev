import P.M58505
import P.M77920

namespace w595962

open NumberField Height Matrix Module Real w807688

def w401219 (g M d D A : ℕ) : Prop :=
  ∀ (K : w870640) [NumberField K] (X : w589644 K) (S : Finset (w793557 K)) (σ : K →+* ℂ) (U : _) (t : Fin (dim X) → _)
    (u : _ →+ w300491 X σ), finrank ℚ K ≤ d → dim X = g → (∀ w ∉ S, w966096 X w) → w236420 (U := U) t u →
    ∃ (L : w870640) (_ : NumberField L) (z : w644027 (8 * g) M L) (N : Matrix _ (Fin (dim X)) ℂ) (R : Matrix _ _ ℂ),
      finrank ℚ L ≤ D ∧ (∀ v, u (R *ᵥ N *ᵥ v) = u v) ∧
      (∀ m : _ ⊕ Fin (8 * g) → ℤ, u (R *ᵥ fromCols z.Ω 1 *ᵥ fun j => (m j : ℂ)) = 0) ∧
      (∀ v, u v = 0 ↔ ∃ m : _ ⊕ Fin (8 * g) → ℤ, N *ᵥ v = fromCols z.Ω 1 *ᵥ fun j => (m j : ℂ)) ∧
      logHeight z.y ≤ A * (∑ w ∈ S, log (Ideal.absNorm w.asIdeal) + log |(discr K : ℝ)| + 1)

def w656138 : Prop := ∃ D : ℕ → ℕ, Computable D ∧ ∀ (g M d A : ℕ) (C : ℕ → ℕ), M ≠ 0 → 8 ∣ M →
  w202749 (8 * g) M C → (∀ n ≤ D (g + M + d), C n ≤ A) → w401219 g M d (D (g + M + d)) (D (g + M + d) * A)

def w491250 (g M d k D A : ℕ) : Prop :=
  ∀ (K : w870640) [NumberField K] (X : w589644 K) (S : Finset (w793557 K)) (σ : K →+* ℂ) (U : _) (t : Fin (dim X) → _)
    (u : _ →+ w300491 X σ) (Ω N : Matrix (Fin (dim X)) (Fin (dim X)) ℂ), finrank ℚ K ≤ d → dim X = g →
    (∀ w ∉ S, w966096 X w) → w236420 (U := U) t u → w242173.K.w421579 Ω → N.det ≠ 0 →
    (∀ v, u (N *ᵥ v) = 0 → ∃ m : _ ⊕ Fin (dim X) → ℤ, v = fromCols Ω 1 *ᵥ fun j => (m j : ℂ)) →
    (∀ m : _ ⊕ Fin (dim X) → ℤ, k • u (N *ᵥ fromCols Ω 1 *ᵥ fun j => (m j : ℂ)) = 0) →
    ∃ (L : w870640) (_ : NumberField L) (z : w644027 (dim X) M L), z.Ω = Ω ∧ finrank ℚ L ≤ D ∧
      logHeight z.y ≤ A * (∑ w ∈ S, log (Ideal.absNorm w.asIdeal) + log |(discr K : ℝ)| + 1)

def w490655 : Prop := ∃ D : ℕ → ℕ, Computable D ∧ ∀ (g M d k A : ℕ) (C : ℕ → ℕ), M ≠ 0 → 8 ∣ M → k ≠ 0 →
  w202749 g M C → (∀ n ≤ D (g + M + d + k), C n ≤ A) →
    w491250 g M d k (D (g + M + d + k)) (D (g + M + d + k) * A)

def w791771 : Prop := ∀ g, ∃ M ≠ 0, 8 ∣ M ∧ ∀ d, ∃ D A, w401219 g M d D A

def w377807 : Prop := ∃ (M : ℕ → ℕ) (D : ℕ → ℕ → ℕ), Computable M ∧ Computable₂ D ∧
  ∀ g, M g ≠ 0 ∧ 8 ∣ M g ∧ ∀ d, w401219 g (M g) d (D g d) (D g d)

end w595962
