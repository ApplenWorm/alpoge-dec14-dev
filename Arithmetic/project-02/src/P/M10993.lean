import P.M71087

noncomputable section
namespace w439130.w845435
open NumberField MvPolynomial IntermediateField Module
open scoped WithZero

abbrev w340002 := AlgebraicClosure ℚ

section
variable (Ω : Type) [Field Ω] [Algebra w340002 Ω]

def w877358 := {v : Valuation Ω ℤᵐ⁰ // Function.Surjective v ∧ ∀ a : w340002, a ≠ 0 → v (algebraMap w340002 Ω a) = 1}

def w541206 (g : ℕ) : Prop := ∃ N : ℤ, ∀ D : w877358 Ω →₀ ℤ, N ≤ D.degree →
  (finrank w340002 (Submodule.span w340002 {f : Ω | ∀ v, v.1 f ≤ WithZero.exp (D v)}) : ℤ) + g = D.degree + 1
end

def w650212 (G : MvPolynomial (Fin 2) w340002) : Prop :=
  Irreducible G ∧ ∃ (Ω : Type) (_ : Field Ω) (_ : Algebra w340002 Ω) (x y : Ω) (g : ℕ),
    Transcendental w340002 x ∧ w340002⟮x, y⟯ = ⊤ ∧ aeval ![x, y] G = 0 ∧ 2 ≤ g ∧ w541206 Ω g

def w363232 : Prop := ∀ (d δ : ℕ) (K : Type) [Field K] [NumberField K] (i : K →+* w340002) (G : MvPolynomial (Fin 2) K)
  (H : ℝ), finrank ℚ K = d → G.totalDegree ≤ δ → w650212 (map i G) → (∀ m, w351061.ht (G.coeff m) ≤ H) →
    ∀ P : Fin 2 → K, eval P G = 0 → ∀ j, w351061.ht (P j) ≤
      (15 * δ * d : ℝ) ^ (2 * 10 ^ 14 * d ^ 3) * (H + Real.log |(discr K : ℝ)| + 1) + (15 * δ * d : ℝ) ^ (2 * 10 ^ 39 * d ^ 3)

end w439130.w845435
