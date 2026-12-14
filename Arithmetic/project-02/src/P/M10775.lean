import P.M31616

section

open w403962.v724242 w403962.w732699
namespace w595962

open NumberField Height Matrix Module Real

def w401219 (g M d D A : ℕ) : Prop :=
  ∀ (K : w158202) [NumberField K] (X : w440208 K) (S : Finset (w745039 K))
    (σ : K →+* ℂ) (U : _) (t : Fin (w752377 X) → _)
    (u : _ →+ w511088 X σ), finrank ℚ K ≤ d → w752377 X = g →
      (∀ w ∉ S, w145920 X w) → w573454 (U := U) t u →
    ∃ (L : w158202) (_ : NumberField L) (z : w644027 (8 * g) M L)
      (N : Matrix _ (Fin (w752377 X)) ℂ) (R : Matrix _ _ ℂ),
      finrank ℚ L ≤ D ∧ (∀ v, u (R *ᵥ N *ᵥ v) = u v) ∧
      (∀ m : _ ⊕ Fin (8 * g) → ℤ, u (R *ᵥ fromCols z.Ω 1 *ᵥ fun j => (m j : ℂ)) = 0) ∧
      (∀ v, u v = 0 ↔ ∃ m : _ ⊕ Fin (8 * g) → ℤ, N *ᵥ v = fromCols z.Ω 1 *ᵥ fun j => (m j : ℂ)) ∧
      logHeight z.y ≤ A * (∑ w ∈ S, log (Ideal.absNorm w.asIdeal) + log |(discr K : ℝ)| + 1)

def w656138 : Prop := ∃ D : ℕ → ℕ, Computable D ∧ ∀ (g M d A : ℕ) (C : ℕ → ℕ), M ≠ 0 → 8 ∣ M →
  w202749 (8 * g) M C → (∀ n ≤ D (g + M + d), C n ≤ A) →
    w401219 g M d (D (g + M + d)) (D (g + M + d) * A)

def w491250 (g M d k D A : ℕ) : Prop :=
  ∀ (K : w158202) [NumberField K] (X : w440208 K) (S : Finset (w745039 K))
    (σ : K →+* ℂ) (U : _) (t : Fin (w752377 X) → _)
    (u : _ →+ w511088 X σ) (Ω N : Matrix (Fin (w752377 X)) (Fin (w752377 X)) ℂ),
      finrank ℚ K ≤ d → w752377 X = g →
    (∀ w ∉ S, w145920 X w) → w573454 (U := U) t u → w021954 Ω →
      N.det ≠ 0 →
    (∀ v, u (N *ᵥ v) = 0 → ∃ m : _ ⊕ Fin (w752377 X) → ℤ, v = fromCols Ω 1 *ᵥ fun j =>
      (m j : ℂ)) →
    (∀ m : _ ⊕ Fin (w752377 X) → ℤ, k • u (N *ᵥ fromCols Ω 1 *ᵥ fun j => (m j : ℂ)) = 0) →
    ∃ (L : w158202) (_ : NumberField L) (z : w644027 (w752377 X) M L), z.Ω = Ω ∧
      finrank ℚ L ≤ D ∧
      logHeight z.y ≤ A * (∑ w ∈ S, log (Ideal.absNorm w.asIdeal) + log |(discr K : ℝ)| + 1)

def w490655 : Prop :=
  ∃ D : ℕ → ℕ, Computable D ∧ ∀ (g M d k A : ℕ) (C : ℕ → ℕ), M ≠ 0 → 8 ∣ M → k ≠ 0 →
  w202749 g M C → (∀ n ≤ D (g + M + d + k), C n ≤ A) →
    w491250 g M d k (D (g + M + d + k)) (D (g + M + d + k) * A)

def w791771 : Prop := ∀ g, ∃ M ≠ 0, 8 ∣ M ∧ ∀ d, ∃ D A, w401219 g M d D A

end w595962

end

namespace w595962

variable {M : ℕ → ℕ} {C : ℕ → ℕ → ℕ}

theorem w877986 (p : w656138) (h : w528229 M C) : w791771 := fun g =>
  have ⟨_, _, p⟩ := p
  have ⟨a, b, c⟩ := h (8 * g)
  ⟨_, a, b, fun d => ⟨_, _, p g _ d _ _ a b c fun _ l =>
    Finset.le_sup (Finset.mem_range_succ_iff.2 l)⟩⟩

end w595962
