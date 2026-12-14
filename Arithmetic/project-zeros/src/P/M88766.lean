module

public import P.M45704

@[expose] public section

noncomputable section

open scoped BigOperators

namespace w920300

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

def w169000 (sh : G → ℕ → ℝ) (K₀ : ℕ) (σ : G) (ξ : ℝ) : ℝ :=
  ∑ p ∈ Finset.Iic ⌊ξ⌋₊ with p.Prime ∧ K₀ < p,
    ∑ j ∈ Finset.Icc 1 ⌊ξ⌋₊ with ((p : ℝ) ^ j ≤ ξ),
      Real.log p * ∑ c ∈ Finset.univ.filter (fun c : G => c ^ j = σ), sh c p

def w636409 (sh : G → ℕ → ℝ) : Prop :=
  ∀ K₀ : ℕ, ∃ C : ℝ, ∀ σ : G, ∀ ξ : ℝ, 1 ≤ ξ →
    |w169000 sh K₀ σ ξ - ξ / Fintype.card G| ≤ C * ξ ^ (9 / 10 : ℝ)

open Classical in
def w812168 (η' : ℝ) (f : ℝ → ℝ) (k₀ k₁ : ℤ) : ℕ :=
  ((Finset.Ico k₀ k₁).filter fun k : ℤ => f (k * η') ≠ f ((k + 1) * η')).card

def w425501 (η' : ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ u : ℝ, f u = f (η' * ⌊u / η'⌋)

def w438198 (sh : G → ℕ → ℝ) (K₀ : ℕ) (Z U : ℝ) (f g : G → ℝ → ℝ) : ℝ :=
  ∑ p ∈ Finset.Iic ⌊Z⌋₊ with p.Prime ∧ K₀ < p,
    ∑ j ∈ Finset.Icc 1 ⌊Z⌋₊ with ((p : ℝ) ^ j ≤ Z),
      Real.log p * ∑ c : G, sh c p * ∑ τ : G,
        ∫ u in (0 : ℝ)..U, f τ (u - j * Real.log p) * g (c ^ j * τ) u * Real.exp (-u)

def w793670 (P : ℕ) (φ : G) (Z U : ℝ) (f : G → ℝ → ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 ⌊Z⌋₊ with ((P : ℝ) ^ k ≤ Z), ∑ τ : G,
    ∫ u in (0 : ℝ)..U, f τ (u - k * Real.log P) * f (φ ^ k * τ) u * Real.exp (-u)

end w920300
