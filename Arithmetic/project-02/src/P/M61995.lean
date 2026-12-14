module
public import P.M53349

@[expose] public section

noncomputable section
namespace w387988.w430892
open NumberField MvPolynomial

def w473788.w606158.v415162 {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}
    {ω : w473788 ρ} (G : ω.w606158) : Prop :=
  ∃ T : Finset k, ∀ (L : Type) [Field L] [Algebra k L] (O : ValuationSubring L), (∀ t ∈ T, algebraMap k L t ∈ O) →
    ∀ (n : ℕ) (P : G.v294081 L) x y, n ≠ 0 → P.v753664 x → (n • P).v753664 y →
      (∃ o, ω.Λ o = ∅ ∧ y o ≠ 0 ∧ ∀ l, y l / y o ∈ O) → ∃ o, ω.Λ o = ∅ ∧ x o ≠ 0 ∧ ∀ l, x l / x o ∈ O

def w804523 : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (r : ℕ) (ι ι' : Type) (ρ : ι → MvPolynomial (Fin (r + 1)) k),
    v178736 ρ → ∀ (ω : w473788 ρ) (G : ω.w606158), ω.v862333 → ω.v556251 → G.v415162 →
    ∀ (E : Type) [Field E] [Algebra k E] [IsAlgClosure k E] (σ : ι' → MvPolynomial (Fin (r + 1)) E), v178736 σ →
    ∀ Γ Γ₀ : AddSubgroup (G.v294081 E), Γ₀.FG → (∀ γ ∈ Γ, ∃ n : ℕ, n ≠ 0 ∧ n • γ ∈ Γ₀) →
      ∃ s : Finset (G.v294081 E × AddSubgroup (G.v294081 E)), ∀ P, (P ∈ Γ ∧ P.w662836 σ) ↔ ∃ c ∈ s, P - c.1 ∈ c.2

end w387988.w430892
