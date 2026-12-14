module
public import P.M35896

@[expose] public section

noncomputable section
namespace w439130.w979832.w041480
open w439130.w979832.w483981

def w718848 (K : ℕ → ℕ) : Prop := ∀ n : ℕ, ∀ X ≥ (1 : ℝ), ∀ (e ζ : Fin 4 → ℤ)
  (T : Finset (Fin 4 → ℤ)), Finset.univ.gcd e = 1 → e ⬝ᵥ ζ = 0 → (∀ i, |(e i : ℝ)| ≤ X ∧ |(ζ i : ℝ)| ≤ X) →
    (∀ y ∈ T, e ⬝ᵥ y = 0 ∧ y ⬝ᵥ (ζ - y) = 0 ∧ ∃ (g : ℤ) (f : Fin 4 → ℤ), y = g • f ∧ f ⬝ᵥ f ≤ e ⬝ᵥ e) →
      (T.card : ℝ) ≤ K n * X ^ (1 / (n + 1) : ℝ)

def w015646 (K : ℕ → ℕ) : Prop := ∀ n m : ℕ, 0 < m → ∀ (S : Finset (Fin 4 → ℤ))
  (a : (Fin 4 → ℤ) → ℂ), (∀ x ∈ S, x ⬝ᵥ x = m) →
    ∑ y ∈ (S ×ˢ S).image (fun p => p.1 + p.2), ‖∑ p ∈ (S ×ˢ S).filter (fun p => p.1 + p.2 = y), a p.1 * a p.2‖ ^ 2 ≤
      K n * (m : ℝ) ^ (1 / (n + 1) : ℝ) * (∑ x ∈ S, ‖a x‖ ^ 2) ^ 2

def w475422 : Prop := ∀ K : ℕ → ℕ, w718848 K → w330378 fun ε => (K ⌈1 / ε⌉₊ : ℝ)

def w115413 : Prop := ∀ K : ℝ → ℝ, w783953 K → w015646 fun n => ⌈K (1 / (n + 1))⌉₊

end w439130.w979832.w041480
