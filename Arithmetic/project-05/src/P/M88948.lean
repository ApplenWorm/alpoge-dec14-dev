module
public import P.M53349

@[expose] public section

noncomputable section
namespace w387988.w430892
open NumberField Height Module MvPolynomial

def w913095 {F τ : Type} [Field F] [NumberField F] (p : MvPolynomial τ F) : ℝ :=
  ∑ α ∈ p.support, logHeight₁ (p.coeff α)

def w256949 (A : ℕ → ℕ) (B : ℕ → ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (F : Type) [Field F] [NumberField F] (r : ℕ) (ι ι' : Type) [Fintype ι] [Fintype ι']
    (ρ : ι → MvPolynomial (Fin (r + 1)) F), v178736 ρ → ∀ (ω : w473788 ρ) (G : ω.w606158), ω.v862333 →
    ω.v556251 → ∀ σ : ι' → MvPolynomial (Fin (r + 1)) F, v178736 σ →
    Fintype.card ι + Fintype.card ι' + r + ω.M + ω.g ≤ g → (∀ i, (ρ i).totalDegree ≤ g) →
    (∀ i, (σ i).totalDegree ≤ g) →
    ∀ (E : Type) [Field E] [Algebra F E] [IsAlgClosure F E] (z : Fin (r + 1) → F) (P : G.v294081 E),
      P.v753664 (fun l => algebraMap F E (z l)) → P.w662836 σ →
      (∃ H : AddSubgroup (G.v294081 E), Infinite H ∧ ∀ b ∈ H, (P + b).w662836 σ) ∨
        logHeight z ≤ A g * (ω.w166049 z + ∑ i, w913095 (ρ i) + ∑ i, w913095 (σ i) +
          ∑ a, ∑ b, ∑ l, w913095 (ω.c a b l)) + B g (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

end w387988.w430892
