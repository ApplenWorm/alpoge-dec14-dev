module
public import P.M53349

@[expose] public section

noncomputable section
namespace w387988.w430892
open NumberField Height Module MvPolynomial

def w960351 (A : ℕ → ℕ) (B : ℕ → ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (k : Type) [Field k] [NumberField k] (θ : k) (r : ℕ) (ι ι' : Type) [Fintype ι] [Fintype ι']
    (ρ : ι → MvPolynomial (Fin (r + 1)) k), v178736 ρ → ∀ (ω : w473788 ρ) (G : ω.w606158), ω.v862333 →
    ω.v556251 → w605312 g θ ρ ω →
    ∀ (F E : Type) [Field F] [NumberField F] [Algebra k F] [Field E] [Algebra k E] [Algebra F E]
      [IsScalarTower k F E] [IsAlgClosure F E] (σ : ι' → MvPolynomial (Fin (r + 1)) F), v178736 σ →
      Fintype.card ι' ≤ g → (∀ i, (σ i).totalDegree ≤ g) → ∀ (z : Fin (r + 1) → F) (P : G.v294081 E),
      P.v753664 (fun l => algebraMap F E (z l)) → P.w662836 σ →
      (∃ H : AddSubgroup (G.v294081 E), Infinite H ∧ ∀ b ∈ H, (P + b).w662836 σ) ∨
        logHeight z ≤ A g * (ω.w166049 z + ∑ i, ∑ α ∈ (σ i).support, logHeight₁ ((σ i).coeff α)) +
          B g (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def w060746 (A : ℕ → ℕ) (B : ℕ → ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (k : Type) [Field k] [NumberField k] (θ : k) (r : ℕ) (ι ι' : Type) [Fintype ι] [Fintype ι']
    (ρ : ι → MvPolynomial (Fin (r + 1)) k), v178736 ρ → ∀ (ω : w473788 ρ) (G : ω.w606158), ω.v862333 →
    ω.v556251 → w605312 g θ ρ ω →
    (∀ j l, ∃ q, w439130.V.w618655.v992012 g q ∧
      aeval (fun o : Option (Fin (r + 1) ⊕ Fin (r + 1)) => o.elim (C θ) X) q = G.law j l) →
    ∀ σ : ι' → MvPolynomial (Fin (r + 1)) k, v178736 σ → (∀ i, v686540 g θ (σ i)) →
    ∀ (F F' E : Type) [Field F] [NumberField F] [Algebra k F] [Field F'] [NumberField F'] [Field E] [Algebra k E]
      [Algebra F F'] [Algebra F E] [Algebra F' E] [IsScalarTower k F E] [IsScalarTower F F' E] [IsAlgClosure F E]
      (z : Fin (r + 1) → F) (y : Fin (r + 1) → F') (P Q : G.v294081 E),
      P.v753664 (fun l => algebraMap F E (z l)) → Q.v753664 (fun l => algebraMap F' E (y l)) → (P - Q).w662836 σ →
      (∃ H : AddSubgroup (G.v294081 E), Infinite H ∧ ∀ b ∈ H, (P - Q + b).w662836 σ) ∨
        logHeight z ≤ A g * (ω.w166049 z + logHeight y / finrank F F') +
          B g (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def w738265 (g : ℕ) : ℕ := (g + 2) ^ (4 * g + 16)

end w387988.w430892
