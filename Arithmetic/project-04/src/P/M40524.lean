import P.M92743

namespace w439130.w680124

open IntermediateField

variable (k K : Type) [Field k] [Field K] [Algebra k K]

variable {k K} in
def w991730 {n : ℕ} (D : Fin n → Derivation k K K) (m : ℕ) (g : K) : Prop :=
  ∀ O : ValuationSubring K, IsDiscreteValuationRing O → (∀ c : k, algebraMap k K c ∈ O) →
    ∃ (a : O) (u : Fin n → O), g = a * (Matrix.of fun i j => D i (u j)).det ^ m

def w285776 : Prop := (⊤ : IntermediateField k K).FG ∧
  ∃ (n : ℕ) (z : Fin n → K) (D : Fin n → Derivation k K K) (m : ℕ) (g : K), IsTranscendenceBasis k z ∧
    (Matrix.of fun i j => D i (z j)) = 1 ∧ 0 < m ∧ g ≠ 0 ∧ w991730 D m g ∧ ∀ i, w991730 D m (g * z i)

def v405209 (m₀ : ℕ → ℕ) : Prop := ∀ (n : ℕ) (k K : Type) [Field k] [CharZero k] [Field K] [Algebra k K]
  (z : Fin n → K) (D : Fin n → Derivation k K K), (∀ a : K, IsAlgebraic k a → a ∈ (⊥ : IntermediateField k K)) →
    w285776 k K → IsTranscendenceBasis k z → (Matrix.of fun i j => D i (z j)) = 1 →
      adjoin k {a | ∃ g g', w991730 D (m₀ n) g ∧ w991730 D (m₀ n) g' ∧ a = g / g'} = ⊤

def w498463 : Prop := ∀ m₀, (∀ n, 0 < m₀ n) → v405209 m₀ → w057328 fun n => n * m₀ n

end w439130.w680124
