module
public import P.M69270
public import P.M82343
public import P.M51912
public import P.M66245

@[expose] public section

noncomputable section
namespace w387988.w607049
open NumberField Height Module MvPolynomial

def w809924 {k : Type} [CommRing k] {r : ℕ} (θ : k)
    (q : MvPolynomial (Option (Fin (r + 1))) ℤ) : MvPolynomial (Fin (r + 1)) k :=
  aeval (fun o : Option (Fin (r + 1)) => o.elim (C θ) X) q

def w605312 (g : ℕ) {k : Type} [Field k] [NumberField k] (θ : k) {r : ℕ} {ι : Type} [Fintype ι]
    (ρ : ι → MvPolynomial (Fin (r + 1)) k) (ω : w352902 ρ) : Prop :=
  IntermediateField.adjoin ℚ {θ} = ⊤ ∧
  (∃ μ : MvPolynomial Unit ℤ, μ ≠ 0 ∧ w439130.V.w618655.v992012 g μ ∧ aeval (fun _ => θ) μ = 0) ∧
  Fintype.card ι ≤ g ∧ r + 1 ≤ g ∧ ω.M ≤ g ∧ ω.g ≤ g ∧
  (∀ i, ∃ q, w439130.V.w618655.v992012 g q ∧ w809924 θ q = ρ i) ∧
  ∀ a b l, ∃ q, w439130.V.w618655.v992012 g q ∧ w809924 θ q = ω.c a b l

def w246333 (A : ℕ → ℕ) (B : ℕ → ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (k : Type) [Field k] [NumberField k] (θ : k) (r : ℕ) (ι : Type) [Fintype ι]
    (ρ : ι → MvPolynomial (Fin (r + 1)) k) (deg : ι → ℕ), (∀ i, (ρ i).IsHomogeneous (deg i)) →
    ∀ ω : w352902 ρ, w605312 g θ ρ ω →
    ∀ (q : MvPolynomial (Option (Fin (r + 1))) ℤ) (e : ℕ), w439130.V.w618655.v992012 g q → 0 < e →
    e ≤ g → (w809924 θ q).IsHomogeneous e →
    ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (z : Fin (r + 1) → F),
      (∀ i, aeval z (ρ i) = 0) → aeval z (w809924 θ q) ≠ 0 →
      logHeight z ≤ A g * w166684 z (aeval z (w809924 θ q)) e +
        B g (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def w089930 (B : ℕ → ℕ → ℕ) : Prop :=
  ∀ (g : ℕ) (k : Type) [Field k] [NumberField k] (θ : k) (r : ℕ) (ι : Type) [Fintype ι]
    (ρ : ι → MvPolynomial (Fin (r + 1)) k) (deg : ι → ℕ), (∀ i, (ρ i).IsHomogeneous (deg i)) →
    ∀ ω : w352902 ρ, ω.v556251 → w605312 g θ ρ ω →
    ∀ (F : Type) [Field F] [NumberField F] [Algebra k F] (z : Fin (r + 1) → F), z ≠ 0 →
      (∀ i, aeval z (ρ i) = 0) → ¬ ω.w733592 (fun l => algebraMap F (AlgebraicClosure F) (z l)) →
      logHeight z ≤ B g (finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|)

def w683582 : Prop :=
  ∀ G G' : ℕ → ℕ, w439130.V.w618655.v383889 4 G G' → w439130.V.w618655.w855058 G w439130.V.w618655.v074912.v602443 →
    w439130.V.w618655.Field.w728494 → w439130.V.w618655.Field.w955944 → w439130.V.w618655.Field.w116457 →
    w439130.V.w618655.w855058 G w439130.V.w618655.Field.w659887 →
    w439130.V.w618655.w855058 G w439130.V.w618655.Field.w921464 →
    w439130.V.w618655.w811703 G (w439130.V.w618655.w300917 G) →
    w246333 G' (w439130.V.w618655.w300917 G')

def w210560 : Prop :=
  ∀ G G' : ℕ → ℕ, w439130.V.w618655.v383889 4 G G' → w439130.V.w618655.w855058 G w439130.V.w618655.v074912.v602443 →
    w439130.V.w618655.Field.w955944 → w439130.V.w618655.w811703 G (w439130.V.w618655.w300917 G) →
    w089930 (w439130.V.w618655.w300917 G')

end w387988.w607049
