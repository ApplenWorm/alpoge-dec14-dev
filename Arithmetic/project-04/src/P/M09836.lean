module
public import P.M81247

@[expose] public section

noncomputable section
namespace w439130.w642147.Frame.w075803
open Polynomial NumberField Height Module w439130.w642147.Frame

def w485762 {F : Type} [Field F] [NumberField F] (M : ℕ) (f : F[X]) (t : F) : ℝ :=
  w997543 (C (f.eval t)⁻¹ * reflect M (taylor t f))

def w324515 {F : Type} [Field F] (w : AbsoluteValue F ℝ) (g : F[X]) : ℝ :=
  ⨆ i : Fin (g.natDegree - 1), w ((w672540 g).coeff (g.natDegree - (i + 2))) ^ ((1 : ℝ) / ((i : ℝ) + 2))

def w390742 : Prop := ∀ N a : ℕ, 1 ≤ N → 1 ≤ a → ∀ (F : Type) [Field F] [NumberField F] (f : F[X]),
  f.Separable → (f.natDegree = a * N ∨ f.natDegree + 1 = a * N) → ∀ s₁ s₂ s₃ : F,
    s₁ ∈ w912490 N f → s₂ ∈ w912490 N f → s₃ ∈ w912490 N f →
      s₁ ≠ s₂ → s₁ ≠ s₃ → s₂ ≠ s₃ →
        ∃ (g : F[X]) (γ : Matrix (Fin 2) (Fin 2) F) (c : F), γ.det ≠ 0 ∧ c ≠ 0 ∧
          v125919 (a * N) γ f = C (c ^ N) * g ∧ g.Monic ∧ g.natDegree = a * N ∧ g.Separable ∧
            w997543 g = w485762 (a * N) f s₁ ∧
            ∃ φ : F → F, Set.InjOn φ (w912490 N f \ {s₁}) ∧ φ s₂ = 0 ∧ φ s₃ = 1 ∧
              ∀ t ∈ w912490 N f, t ≠ s₁ →
                φ t ∈ w912490 N g ∧ w313817 g (φ t) = w485762 (a * N) f t

end w439130.w642147.Frame.w075803
