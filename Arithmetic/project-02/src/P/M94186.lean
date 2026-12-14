import Mathlib

namespace w439130.w893729

open Module NumberField MvPolynomial

def w723644 : Prop := ∀ (ι : Type) [Fintype ι] (A : Finset (MvPolynomial ι ℤ)) (d : ℕ) (ε : ℝ), 0 < ε →
  ∃ Z : ∀ n, Finset (MvPolynomial (Fin n) ℤ), (∀ n, 0 ∉ Z n) ∧ ∀ (E : Type) [Field E] [NumberField E] (x : ι → E),
    finrank ℚ E ≤ d → (∀ l, x l ≠ 0) → ∃ (s : ℕ) (u : Fin s → ι → E),
      (∀ a, ∀ p ∈ A, aeval x p = 0 → ∑ l, u a l * aeval x (pderiv l p) = 0) ∧
      (∀ n ≤ d, ∀ T : Fin n → ι, (∃ p ∈ Z n, aeval (x ∘ T) p = 0) ∨ LinearIndependent E fun t a => u a (T t)) ∧
      (∀ (φ : E →+* E) l l', φ (x l) = x l' → ∀ a, φ (u a l) = u a l') ∧
      (∀ (v : InfinitePlace E) a l, v (u a l / x l) ≤ Real.exp (ε * ∑ l, Height.logHeight₁ (x l))) ∧
      ∀ q : Nat.Primes, ∃ ρ : Fin s → ℚ, (∀ a, padicNorm q (ρ a) ≤ (q : ℕ)) ∧ ∀ w : FinitePlace E,
        w ((q : ℕ) : E) < 1 → ∀ l, ∃ c : E, w c ≤ 1 ∧ (w (x l) = 1 → w c < 1) ∧ ∀ a, w (u a l / x l - c * ρ a) ≤ 1

end w439130.w893729
