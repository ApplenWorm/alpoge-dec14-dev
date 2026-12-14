module
public import P.M26613

@[expose] public section

noncomputable section
namespace w387988.w430892
open NumberField Height Module MvPolynomial w439130.V.w618655

def w781679 (A : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (k : Type) [Field k] [NumberField k] (θ : k) (r : ℕ) (ι ι' : Type) [Fintype ι]
    (ρ : ι → MvPolynomial (Fin (r + 1)) k), v178736 ρ → ∀ (ω : w473788 ρ) (G : ω.w606158), ω.v862333 →
    ω.v556251 → w605312 g θ ρ ω → G.w984725 g θ →
    ∀ (K : Type) [Field K] [Algebra k K] (o : Fin (r + 1)) (ζ : Fin (r + 1) → K), ω.v079265 o ζ →
    ∀ σ : ι' → MvPolynomial (Fin (r + 1)) k, v178736 σ → (∀ i, v686540 g θ (σ i)) →
    ∀ (F E : Type) [Field F] [NumberField F] [Algebra k F] [Field E] [Algebra k E] [Algebra F E]
      [IsScalarTower k F E] [IsAlgClosure F E] (N : ℕ),
      ∃ s : Finset (G.v294081 E × AddSubgroup (G.v294081 E)), s.card ≤ A (g + N + (discr F).natAbs) ∧
        (∀ c ∈ s, ∀ b ∈ c.2, (c.1 + b).w662836 σ) ∧ ∀ (z : Fin (r + 1) → F) (P : G.v294081 E),
          P.v753664 (fun l => algebraMap F E (z l)) → P.w662836 σ → ω.w166049 z ≤ N → ∃ c ∈ s, P - c.1 ∈ c.2

def w975315 (A : ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (k : Type) [Field k] [NumberField k] (θ : k) (r : ℕ) (ι ι' : Type) [Fintype ι]
    (ρ : ι → MvPolynomial (Fin (r + 1)) k), v178736 ρ → ∀ (ω : w473788 ρ) (G : ω.w606158), ω.v862333 →
    ω.v556251 → (∀ b, ω.Λ b = ∅) → w605312 g θ ρ ω → G.w984725 g θ →
    ∀ (K : Type) [Field K] [Algebra k K] (o : Fin (r + 1)) (ζ : Fin (r + 1) → K), ω.v079265 o ζ →
    ∀ σ : ι' → MvPolynomial (Fin (r + 1)) k, v178736 σ → (∀ i, v686540 g θ (σ i)) →
    ∀ (F E : Type) [Field F] [NumberField F] [Algebra k F] [Field E] [Algebra k E] [Algebra F E]
      [IsScalarTower k F E] [IsAlgClosure F E],
      ∃ s : Finset (G.v294081 E × AddSubgroup (G.v294081 E)), s.card ≤ A (g + (discr F).natAbs) ∧
        (∀ c ∈ s, ∀ b ∈ c.2, (c.1 + b).w662836 σ) ∧ ∀ (P : G.v294081 E) (n : ℕ) (z : Fin (r + 1) → F), P.w662836 σ → n ≠ 0 →
          (n • P).v753664 (fun l => algebraMap F E (z l)) → ∃ c ∈ s, P - c.1 ∈ c.2

def w451656 : Prop := ∀ G G', v383889 1 G G' → w517497 G (w300917 G) → w781679 G'

def w517251 : Prop := ∀ G G', v383889 1 G G' → w731597 G → w975315 G'

end w387988.w430892
