import P.M23269
import P.M50007
import P.M82765

section

noncomputable section
namespace w403962.w179356.w915357
open w439130 w439130.v262029 w439130.v262029.w451509 w439130.v262029.w451509.v502029 NumberField Module

def w765814 (c : ℕ → ℕ) : Prop :=
  ∀ n : ℕ, ∀ (K : Type) [Field K] [NumberField K] (σ : K →+* ℂ)
  (m : ℕ), finrank ℚ K = n + 1 → (∀ x, w290609.w795069 m (σ x)) → ∃ α : (Fin (n + 1) →
      Fin (n + 1)) → K,
    IntermediateField.adjoin ℚ (Set.range α) = ⊤ ∧ ∀ π, α π = 0 ∨
      ∃ z, w290609.v379691 m π z ∧ ‖z‖ ≤ Real.exp (c n * (1 + Real.log |(discr K : ℝ)|)) ∧ z
          0 = σ (α π)

def w765722 (J₀ : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ (n c g : ℕ) (π : Fin (n + 1) → Fin (n + 1)) (J : ℝ),
  (J₀ n c g : ℝ) ≤ J → ∀ (m : ℕ) (T : Finset ℂ), 0 < m → (m : ℝ) ≤ Real.exp J →
    (∀ t ∈ T, ∃ z, w290609.v379691 m π z ∧ ‖z‖ ≤ Real.exp (c * J) ∧ z 0 = t) → (T.card : ℝ)
        ≤
        Real.exp (J / (g + 1))

def w487323 (n : ℕ) : ℕ := 2 * (n + 1) + w693281.w153122 (n + 1)

def w124661 (c : ℕ → ℕ) (J₀ : ℕ → ℕ → ℕ → ℕ) (d g : ℕ) : ℕ :=
  2 ^ d ^ d * 3 ^ (J₀ (d - 1) (c (d - 1)) (d ^ d * (g + 1) - 1) + 1)

def w863288 : Prop := ∀ (c : ℕ → ℕ) (J₀ : ℕ → ℕ → ℕ → ℕ), w290609.w133421 →
  w765814 c → w765722 J₀ → w077639 (w124661 c J₀)

end w403962.w179356.w915357
