import P.M36443
import P.M50007
import P.M94603
import P.M82765

section

noncomputable section
namespace w439130.V.w704960
open NumberField Module w351061 Polynomial Matrix
open Fintype (card)

def v015178 {Φ : Type} {s : ℕ} (μ : Φ → Fin s → ℚ) (I : Fin s → Φ) : ℚ := (Matrix.of fun a k => μ (I k) a).det

def w289413 {Φ : Type} {s : ℕ} (f : Φ → ℚ) (μ : Φ → Fin s → ℚ) (V : ℝ) : Prop :=
  ∀ (a : InfinitePlace ℚ → Fin s → Φ) (b : FinitePlace ℚ → Fin s → Φ), (∀ w, v015178 μ (a w) ≠ 0) →
    (∀ w, v015178 μ (b w) ≠ 0) → w439130.V.w449595 (v015178 μ) (fun I k => f (I k)) a b ≤ V

def w306930 {Φ : Type} {s : ℕ} (M : ℕ) (f : Φ → ℚ) (μ : Φ → Fin s → ℚ) (v : Fin s → ℚ) : Prop :=
  ∀ (φ : Φ) (q : ℕ), q.Prime → padicNorm q (v ⬝ᵥ μ φ) ≤ if q ∣ M ∨ padicNorm q (f φ) = 1 then 1 else q

def w843301 : Prop := ∀ (s : ℕ) (Φ : Type) [Fintype Φ] (ν : Φ → Fin s → ℚ) (V : ℝ),
  (∀ a, Pi.single a 1 ∈ Submodule.span ℤ (Set.range ν)) →
  (∀ b : Nat.Primes → Fin s → Φ, (∀ q, v015178 ν (b q) ≠ 0) → ∑ᶠ q, Real.log (w403962.w322274.w440787 (some q) (v015178 ν (b q))) ≤ V) →
    ∃ (C : ℕ) (cl : (Fin s → ℤ) → Fin C), (C : ℝ) ≤ Real.exp V ∧
      ∀ y y', cl y = cl y' → ∀ φ, ∃ t : ℤ, (fun a => ((y a - y' a : ℤ) : ℚ)) ⬝ᵥ ν φ = t

def w132979 : Prop := ∀ (s : ℕ) (Φ : Type) [Fintype Φ] (f : Φ → ℚ) (μ : Φ → Fin s → ℚ) (V : ℝ) (M ρ C : ℕ)
  (w300727 : (Fin s → ℚ) → Fin C), (∀ φ, f φ ≠ 0) → 0 < M → w289413 f μ V → C * M * Real.exp V < ρ ^ s →
    ∃ v v', v ≠ v' ∧ w300727 v = w300727 v' ∧ (∀ φ, |v ⬝ᵥ μ φ| ≤ s * ρ ∧ |v' ⬝ᵥ μ φ| ≤ s * ρ) ∧ w306930 M f μ (v - v')

def w361134 : Prop := ∀ (n : ℕ) (K : Type) [Field K] [NumberField K] (σ : K →+* ℂ) (m : ℕ),
  finrank ℚ K = n + 1 → (∀ x, w403962.w290609.w795069 m (σ x)) → ∃ α : (Fin (n + 1) → Fin (n + 1)) → K,
    IntermediateField.adjoin ℚ (Set.range α) = ⊤ ∧ ∀ π, α π = 0 ∨ ∃ z, w403962.w290609.v379691 m π z ∧
      ‖z‖ ≤ Real.exp ((2 * (n + 1) + w403962.w693281.w153122 (n + 1) : ℕ) * (1 + Real.log |(discr K : ℝ)|)) ∧ z 0 = σ (α π)

def w840427 : Prop := w403962.w322274.v786994.w416564 → w403962.w322274.v131027.w110534 → w843301 → w132979

end w439130.V.w704960
