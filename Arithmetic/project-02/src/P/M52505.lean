module
public import P.M62209

@[expose] public section

noncomputable section
namespace w387988.w430892
open NumberField Height Module MvPolynomial w607049

def w473788.w048032 {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k}
    (ω : w473788 ρ) {K : Type} [Field K] [Algebra k K] (o : Fin (r + 1)) (ξ : Fin (r + 1) → K) : Prop :=
  ∀ D : Derivation k K K, (∀ a, ω.v080867 a o ξ D ∈ (algebraMap k K).range) →
    ∀ b l, D (ξ l / ξ b) ∈ Algebra.adjoin k (Set.range fun j => ξ j / ξ b)

def w047443 (A : ℕ → ℕ) (B : ℕ → ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (k : Type) [Field k] [NumberField k] (θ : k) (r : ℕ) (ι : Type) [Fintype ι]
    (ρ : ι → MvPolynomial (Fin (r + 1)) k), v178736 ρ → ∀ (ω : w473788 ρ) (G : ω.w606158), ω.v862333 →
    ω.v556251 → w605312 g θ ρ ω →
    ∀ (K : Type) [Field K] [Algebra k K] (o : Fin (r + 1)) (ξ : Fin (r + 1) → K), ω.v079265 o ξ →
    ω.w048032 o ξ → ∀ (s : MvPolynomial (Fin (r + 1)) k) (e : ℕ), s.IsHomogeneous e → v686540 g θ s →
    ω.v354052 ξ s → ω.w524619 o ξ (fun _ : Unit => s) →
    ∃ (q : MvPolynomial (Fin (r + 1)) k) (m : ℕ), v686540 (A g) θ q ∧ q.IsHomogeneous m ∧ aeval ξ q ≠ 0 ∧
      ∀ (F E : Type) [Field F] [NumberField F] [Algebra k F] [Field E] [Algebra k E] [Algebra F E]
        [IsScalarTower k F E] [IsAlgClosure F E] (z : Fin (r + 1) → F) (P : G.v294081 E),
        P.v753664 (fun l => algebraMap F E (z l)) →
        (∃ H : AddSubgroup (G.v294081 E), Infinite H ∧ ∀ b ∈ H, (P + b).w662836 fun _ : Unit => q) ∨
          (e - 1 / (g + 1) : ℝ) * logHeight z ≤ w166684 z (aeval z s) e + A g * ω.w166049 z +
            B g (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def w238269 (A : ℕ → ℕ) (B : ℕ → ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (k : Type) [Field k] [NumberField k] (θ : k) (r : ℕ) (ι : Type) [Fintype ι]
    (ρ : ι → MvPolynomial (Fin (r + 1)) k), v178736 ρ → ∀ (ω : w473788 ρ) (G : ω.w606158), ω.v862333 →
    ω.v556251 → w605312 g θ ρ ω →
    ∀ (K : Type) [Field K] [Algebra k K] (o : Fin (r + 1)) (ξ : Fin (r + 1) → K), ω.v079265 o ξ →
    ω.w048032 o ξ → ∀ (ι' : Type) [Fintype ι'] (σ : ι' → MvPolynomial (Fin (r + 1)) k) (e : ℕ),
    (∀ i, (σ i).IsHomogeneous e) → Fintype.card ι' ≤ g → (∀ i, v686540 g θ (σ i)) → ω.w289368 K σ → ω.w524619 o ξ σ →
    ∃ (q : MvPolynomial (Fin (r + 1)) k) (m : ℕ), v686540 (A g) θ q ∧ q.IsHomogeneous m ∧ aeval ξ q ≠ 0 ∧
      ∀ (F E : Type) [Field F] [NumberField F] [Algebra k F] [Field E] [Algebra k E] [Algebra F E]
        [IsScalarTower k F E] [IsAlgClosure F E] (z : Fin (r + 1) → F) (P : G.v294081 E),
        P.v753664 (fun l => algebraMap F E (z l)) →
        (∃ H : AddSubgroup (G.v294081 E), Infinite H ∧ ∀ b ∈ H, (P + b).w662836 fun _ : Unit => q) ∨
          (e - 1 / (g + 1) : ℝ) * logHeight z ≤ logHeight (fun i => aeval z (σ i)) + A g * ω.w166049 z +
            B g (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def v231767 {F n ι' : Type} [Field F] [NumberField F] (e : ℕ) (x : n → F) (t : ι' → F) (V : Finset (FinitePlace F)) :
    ℝ :=
  ∑ v : InfinitePlace F, v.mult * Real.log ((⨆ l, v (x l)) ^ e / ⨆ i, v (t i)) +
    ∑ w ∈ V, Real.log ((⨆ l, w (x l)) ^ e / ⨆ i, w (t i))

def w687624 (A : ℕ → ℕ) (B : ℕ → ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (k : Type) [Field k] [NumberField k] (θ : k) (r : ℕ) (ι : Type) [Fintype ι]
    (ρ : ι → MvPolynomial (Fin (r + 1)) k), v178736 ρ → ∀ (ω : w473788 ρ) (G : ω.w606158), ω.v862333 →
    ω.v556251 → (∀ b, ω.Λ b = ∅) → w605312 g θ ρ ω → G.w984725 g θ →
    ∀ (K : Type) [Field K] [Algebra k K] (o : Fin (r + 1)) (ξ : Fin (r + 1) → K), ω.v079265 o ξ →
    ∀ (ι' : Type) [Fintype ι'] (σ : ι' → MvPolynomial (Fin (r + 1)) k) (e : ℕ), (∀ i, (σ i).IsHomogeneous e) →
    Fintype.card ι' ≤ g → (∀ i, v686540 g θ (σ i)) →
    ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (z : Fin (r + 1) → F), z ≠ 0 → (∀ i, aeval z (ρ i) = 0) →
      (∃ i, aeval z (σ i) ≠ 0) → ∀ V : Finset (FinitePlace F),
      v231767 e z (fun i => aeval z (σ i)) V ≤ (1 / (g + 1) : ℝ) * logHeight z +
        A g * ∑ w ∈ V, Real.log (Ideal.absNorm w.maximalIdeal.asIdeal) +
          B g (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def w553932 : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (r : ℕ) (ι : Type) (ρ : ι → MvPolynomial (Fin (r + 1)) k),
    v178736 ρ → ∀ (ω : w473788 ρ) (_ : ω.w606158), ω.v862333 → ω.v556251 →
    ∀ (K : Type) [Field K] [Algebra k K] (o : Fin (r + 1)) (ξ : Fin (r + 1) → K), ω.v079265 o ξ →
      (∀ b, ω.Λ b = ∅) → ω.w048032 o ξ

end w387988.w430892
