import Mathlib

noncomputable section

open MvPolynomial NumberField

namespace w675311

def v651840 : Prop := ∀ (K : Type) [Field K] [CharZero K] (p : ℕ) (τ : Fin p → K), (⊤ : IntermediateField ℚ K).FG →
  AlgebraicIndependent ℚ τ → ∃ (q : ℕ) (ξ : Fin p ⊕ Fin q → K) (δ : Fin p ⊕ Fin q → Derivation ℚ K K),
    IsTranscendenceBasis ℚ ξ ∧ (∀ a, ξ (.inl a) = τ a) ∧ ∀ a b, δ a (ξ b) = if a = b then 1 else 0

def v281166 : Prop := ∀ (K σ ν : Type) [Field K] [CharZero K] [Fintype ν] [DecidableEq σ] [DecidableEq ν] (x : σ ⊕ ν → K),
  IsTranscendenceBasis ℚ (x ∘ .inl) → ∃ ρ : ν → MvPolynomial (σ ⊕ ν) ℤ, (∀ i, aeval x (ρ i) = 0) ∧
    (Matrix.of fun i j => aeval x (pderiv (.inr j) (ρ i))).det ≠ 0

def w615724 : Prop := ∀ (σ : Type) [Fintype σ] (e c : ℕ), ∃ Q : MvPolynomial σ ℤ, Q ≠ 0 ∧
  ∀ P : MvPolynomial σ ℤ, P ≠ 0 → P.totalDegree ≤ e → (∀ a, (P.coeff a).natAbs ≤ c) → P ∣ Q

def w551459 : Prop := ∀ (F : Type) [Field F] [NumberField F], (∀ w : FinitePlace F, IsNonarchimedean w.1 ∧
    1 ≤ (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) ∧ ∃ O : ValuationSubring F, ∀ a, (a ∈ O ↔ w a ≤ 1) ∧
      (O.valuation a = 1 ↔ w a = 1)) ∧ ∀ (x : F) (m M M₀ : ℕ), 0 < M → 0 < M₀ → ∃ B : FinitePlace F → ℝ,
  (Function.support B).Finite ∧ (∀ w, Real.exp (-B w) * max 1 (w x) =
    if w (M : F) = 1 ∧ w (M₀ : F) = 1 then 1 else (Ideal.absNorm w.maximalIdeal.asIdeal : ℝ) ^ m / w (M₀ : F)) ∧
  Height.logHeight₁ x ≤ ∑ w : InfinitePlace F, w.mult * Real.log (max 1 (w x)) + ∑ᶠ w, B w +
    Module.finrank ℚ F * (m * Real.log M + (m + 1) * Real.log M₀)

end w675311
