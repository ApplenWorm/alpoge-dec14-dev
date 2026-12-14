import P.M91941

set_option autoImplicit false
namespace w258468.w872511
open IntermediateField GT
section
variable {k K : Type} [Field k] [Field K] [Algebra k K] {n : ℕ} (D : Fin n → Derivation k K K) (μ : ValuationSubring K → ℕ)
def v160468 (m : ℕ) (g : K) : Prop := ∀ O : ValuationSubring K, IsDiscreteValuationRing O → (∀ c : k, algebraMap k K c ∈ O) → ∀ π : O, Irreducible π →
  ∃ u : Fin n → O, O.valuation (g * π ^ (m - m ⌈/⌉ μ O)) ≤ O.valuation (Matrix.of fun i j => D i (u j)).det ^ m
def w546738 (m : ℕ) : IntermediateField k K := adjoin k {a | ∃ g g', v160468 D μ m g ∧ v160468 D μ m g' ∧ a = g / g'}
end
def w067722 (p : ∀ (n : ℕ) (k K : Type) [Field k] [Field K] [Algebra k K], (Fin n → Derivation k K K) → Prop) : Prop :=
  ∀ (n : ℕ) (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K] (z : Fin n → K) (D : Fin n → Derivation k K K),
    (⊤ : IntermediateField k K).FG → w803620.v775441 k K → IsTranscendenceBasis k z → (Matrix.of fun i j => D i (z j)) = 1 → p n k K D
def w206550 : Prop := w067722 fun n _ K _ _ _ D => ∀ (μ : ValuationSubring K → ℕ) (T : Finset K), (∀ O, (∀ t ∈ T, t ∈ O) → μ O = 1) →
  (∃ l, Algebra.IsAlgebraic (w546738 D μ l) K) → ∀ m ≥ 2 ^ 2 ^ (n + 12), w546738 D μ m = ⊤
def w380666 : Prop := w067722 fun n k K _ _ _ D => w909576 k K → ∀ m ≥ 2 ^ 2 ^ (n + 12), adjoin k {a | ∃ g g', v703907 D m g ∧ v703907 D m g' ∧ a = g / g'} = ⊤
def w208750 : Prop := w067722 fun n k K _ _ _ D => IsAlgClosed k → w909576 k K → ∀ v : ℝ,
  (∀ᶠ j : ℕ in Filter.atTop, (Module.finrank k (Submodule.span k {g | v703907 D j g}) : ℝ) ≤ v * j ^ n) → Finite (K ≃ₐ[k] K) ∧ (Nat.card (K ≃ₐ[k] K) : ℝ) ≤ 2 ^ (n * 2 ^ (n + 13)) * v
end w258468.w872511
