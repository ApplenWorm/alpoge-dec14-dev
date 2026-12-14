module
public import P.M54019

@[expose] public section

noncomputable section
namespace w387988.w430892
open NumberField Module MvPolynomial

def w802628 (p : ∀ {r : ℕ}, (Fin (r + 1) → Finset (Fin (r + 1))) → Prop) : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (r : ℕ) (ι : Type) (ρ : ι → MvPolynomial (Fin (r + 1)) k), v178736 ρ →
  ∀ (ω : w473788 ρ) (G : ω.w606158), ω.v862333 → ω.v556251 → p ω.Λ →
  ∀ (E K : Type) [Field E] [Field K] [Algebra k E] [IsAlgClosure k E] [Algebra E K] [Algebra k K]
    [IsScalarTower k E K] (o : Fin (r + 1)) (ξ : Fin (r + 1) → K), ω.w402805 o ξ →
    IntermediateField.adjoin E (Set.range ξ) = ⊤ → ∀ Γ : AddSubgroup (G.v294081 E), Γ.FG →
    (∀ q : MvPolynomial (Fin (r + 1)) E, aeval ξ q ≠ 0 → ∃ γ ∈ Γ, ∃ x, γ.v753664 x ∧ eval x q ≠ 0 ∧
      ∀ q' : MvPolynomial (Fin (r + 1)) E, aeval ξ q' = 0 → eval x q' = 0) →
    w405644 (fun (D : Derivation E K K) a => ω.v080867 a o ξ D) fun _ => True

def w858923 : Prop :=
  ∀ (k : Type) [Field k] (r : ℕ) (ι : Type) (ρ : ι → MvPolynomial (Fin (r + 1)) k), v178736 ρ →
  ∀ (ω : w473788 ρ) (G : ω.w606158) (E : Type) [Field E] [Algebra k E] [Algebra.IsAlgebraic k E]
    (Γ : AddSubgroup (G.v294081 E)), Γ.FG → ∃ F : IntermediateField k E, FiniteDimensional k F ∧
      ∀ γ ∈ Γ, ∀ x b, γ.v753664 x → x b = 1 → ∀ l, x l ∈ F

def w326263 : Prop := ∀ p : ∀ {r : ℕ}, (Fin (r + 1) → Finset (Fin (r + 1))) → Prop,
  w802628 p → w883088 → w717716 p

end w387988.w430892
