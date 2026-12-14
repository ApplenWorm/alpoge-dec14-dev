module
public import P.M53349

@[expose] public section

noncomputable section
namespace w387988.w430892
open NumberField Height Module MvPolynomial w607049

namespace w473788
variable {k : Type} [Field k] {r : ℕ} {ι ι' : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k} (ω : w473788 ρ)
  {K : Type} [Field K] [Algebra k K]

def v079265 (o : Fin (r + 1)) (ξ : Fin (r + 1) → K) : Prop :=
  ω.w402805 o ξ ∧ IntermediateField.adjoin k (Set.range ξ) = ⊤ ∧
    ∀ (L : Type) [Field L] [Algebra k L] (P : ω.v294081 L) (q : MvPolynomial (Fin (r + 1)) k) (m : ℕ),
      q.IsHomogeneous m → aeval ξ q = 0 → aeval P.1.rep q = 0

def w524619 (o : Fin (r + 1)) (ξ : Fin (r + 1) → K) (σ : ι' → MvPolynomial (Fin (r + 1)) k) : Prop :=
  ∀ (O : ValuationSubring K) (b : Fin (r + 1)), (∀ c, algebraMap k K c ∈ O) → ξ b ≠ 0 → (∀ l, ξ l / ξ b ∈ O) →
    ∃ (i : ι') (w : List (Derivation k K K)), (∀ D ∈ w, ∀ a, ω.v080867 a o ξ D ∈ (algebraMap k K).range) ∧
      1 ≤ O.valuation (w.foldr (fun D f => D f) (aeval (fun l => ξ l / ξ b) (σ i)))

def v354052 (ξ : Fin (r + 1) → K) (s : MvPolynomial (Fin (r + 1)) k) : Prop :=
  ∀ b, ω.Λ b = ∅ → ξ b ≠ 0 → (RingHom.ker (aeval fun l => ξ l / ξ b : _ →ₐ[k] K) ⊔ Ideal.span {s}).IsRadical

def w289368 (K : Type) [Field K] [Algebra k K] (σ : ι' → MvPolynomial (Fin (r + 1)) k) : Prop :=
  ∀ (L : Type) [Field L] [Algebra k L] (b : Fin (r + 1)) (x : Fin (r + 1) → L), ω.w402805 b x →
    (∀ i, aeval x (σ i) = 0) → Algebra.trdeg k (IntermediateField.adjoin k (Set.range x)) + 2 ≤ Algebra.trdeg k K

end w473788

def w849153 : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (r : ℕ) (ι : Type) [Finite ι] (ρ : ι → MvPolynomial (Fin (r + 1)) k),
    v178736 ρ → ∀ (ω : w473788 ρ) (G : ω.w606158), ω.v862333 → ω.v556251 →
    ∀ (K : Type) [Field K] [Algebra k K] (o : Fin (r + 1)) (ξ : Fin (r + 1) → K), ω.v079265 o ξ →
    ∀ (s : MvPolynomial (Fin (r + 1)) k) (e : ℕ), s.IsHomogeneous e → ω.v354052 ξ s → ω.w524619 o ξ (fun _ : Unit => s) →
    ∀ ε > (0 : ℝ), ∃ (q : MvPolynomial (Fin (r + 1)) k) (m : ℕ) (A : ℝ) (B : ℕ → ℝ), q.IsHomogeneous m ∧ aeval ξ q ≠ 0 ∧
      ∀ (F E : Type) [Field F] [NumberField F] [Algebra k F] [Field E] [Algebra k E] [Algebra F E]
        [IsScalarTower k F E] [IsAlgClosure F E] (z : Fin (r + 1) → F) (P : G.v294081 E),
        P.v753664 (fun l => algebraMap F E (z l)) →
        (∃ H : AddSubgroup (G.v294081 E), Infinite H ∧ ∀ b ∈ H, (P + b).w662836 fun _ : Unit => q) ∨
          (e - ε) * logHeight z ≤ w166684 z (aeval z s) e + A * ω.w166049 z +
            B (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def w600196 : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (r : ℕ) (ι : Type) [Finite ι] (ρ : ι → MvPolynomial (Fin (r + 1)) k),
    v178736 ρ → ∀ (ω : w473788 ρ) (G : ω.w606158), ω.v862333 → ω.v556251 →
    ∀ (K : Type) [Field K] [Algebra k K] (o : Fin (r + 1)) (ξ : Fin (r + 1) → K), ω.v079265 o ξ →
    ∀ (ι' : Type) [Finite ι'] (σ : ι' → MvPolynomial (Fin (r + 1)) k) (e : ℕ), (∀ i, (σ i).IsHomogeneous e) →
    ω.w289368 K σ → ω.w524619 o ξ σ →
    ∀ ε > (0 : ℝ), ∃ (q : MvPolynomial (Fin (r + 1)) k) (m : ℕ) (A : ℝ) (B : ℕ → ℝ), q.IsHomogeneous m ∧ aeval ξ q ≠ 0 ∧
      ∀ (F E : Type) [Field F] [NumberField F] [Algebra k F] [Field E] [Algebra k E] [Algebra F E]
        [IsScalarTower k F E] [IsAlgClosure F E] (z : Fin (r + 1) → F) (P : G.v294081 E),
        P.v753664 (fun l => algebraMap F E (z l)) →
        (∃ H : AddSubgroup (G.v294081 E), Infinite H ∧ ∀ b ∈ H, (P + b).w662836 fun _ : Unit => q) ∨
          (e - ε) * logHeight z ≤ logHeight (fun i => aeval z (σ i)) + A * ω.w166049 z +
            B (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def w570587 : Prop :=
  ∀ (k : Type) [Field k] [NumberField k] (r : ℕ) (ι : Type) [Finite ι] (ρ : ι → MvPolynomial (Fin (r + 1)) k),
    v178736 ρ → ∀ (ω : w473788 ρ) (_ : ω.w606158), ω.v862333 → ω.v556251 →
    ∀ (K : Type) [Field K] [Algebra k K] (o : Fin (r + 1)) (ξ : Fin (r + 1) → K), ω.v079265 o ξ →
    (∀ b, ω.Λ b = ∅) → ∀ (ι' : Type) (σ : ι' → MvPolynomial (Fin (r + 1)) k), v178736 σ →
      (∃ i, aeval ξ (σ i) ≠ 0) → ω.w524619 o ξ σ

end w387988.w430892
