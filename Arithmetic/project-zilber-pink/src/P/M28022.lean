import P.M58304
import P.M16618
set_option autoImplicit false
noncomputable section
namespace w230523
open Matrix Complex

def w491372 : Prop := ∀ n : ℕ, ∀ R₀ : ℕ, w299695.w524132 R₀ → n ≤ R₀ → ∃ c : ℕ, c ≤ w299695.E 1 R₀ ∧
  ∀ (d : ℕ) (η s : ℝ), 0 ≤ η → 0 < s → ∃ M : ℕ, 0 < M ∧
  2 * 2 ^ n * d * (Real.log (2 * M ^ n + 1) + η) + Real.log 3 < M ^ 2 / (90 * s) ∧
  (2 * M ^ n : ℝ) ≤ (d + η + s + 2) ^ c
def w938617 : Prop := ∀ (ι : Type) [Fintype ι] [DecidableEq ι], ∀ R₀ : ℕ, w299695.w524132 R₀ → Fintype.card ι ≤ R₀ → ∃ c : ℕ, c ≤ w299695.E 2 R₀ ∧
  ∀ (E : Matrix ι ι ℤ) (J : Matrix ι ι ℝ)
  (θ : (ι → ℝ) → ℂ) (k : IntermediateField ℚ ℂ) [FiniteDimensional ℚ k] (η : ℝ)
  (L : AddSubgroup (ι → ℤ)) (N' : ℕ) (ω : ι → ℤ) (W : Submodule ℝ (ι → ℝ)), w385834 E J θ → v441415 k θ η →
  0 < N' → (∀ a : ι → ℤ, N' • a ∈ L) → (∀ a ∈ L, ∃ b : ι → ℤ, a = 2 • b) → ω ∈ L → ω ≠ 0 →
  v419327 E θ k (fun _ u => ∀ a ∈ L, u *ᵥ a ∈ L) → IsLeast (w470615 J (w011396 ω)) W →
  ∃ δ : ℕ, 0 < δ ∧ (δ : ℝ) ≤ (Module.finrank ℚ k + η + w142498 E J (w011396 ω) + 2) ^ c ∧
    ∀ w ∈ W, ∀ w' ∈ W, Dual E L w → Dual E L w' → ∃ z : ℤ, δ * v407895 E w w' = z

end w230523
