module
public import P.M05609

@[expose] public section

noncomputable section

namespace w439130.w290523.w451509.v686540

open w351061 w439130.w165611 IsDedekindDomain NumberField Real Module Height MvPolynomial

def w750528 : Prop :=
  ∀ {σ : Type} (P Q : MvPolynomial σ ℤ), w661807 (P + Q) ≤ w661807 P + w661807 Q

def w656885 : Prop :=
  ∀ {σ : Type} (P Q : MvPolynomial σ ℤ), w661807 (P * Q) ≤ w661807 P * w661807 Q

def w511189 : Prop :=
  ∀ {σ : Type} (P : MvPolynomial σ ℤ) (n : ℕ), w661807 (homogeneousComponent n P) ≤ w661807 P

def w020457 : Prop :=
  ∀ {σ τ : Type} (G : MvPolynomial σ ℤ) (f : σ → MvPolynomial τ ℤ) (L : ℕ), 1 ≤ L →
    (∀ v, w661807 (f v) ≤ L) → w661807 (bind₁ f G) ≤ w661807 G * L ^ G.totalDegree

def w593870 : Prop := w750528 → w656885 → w020457

def w833065 : Prop :=
  ∀ {ι σ : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) (g : ι → ℕ),
    (∀ i ∈ s, w439130.V.w618655.v992012 (g i) (f i)) →
      w439130.V.w618655.v992012 (∑ i ∈ s, g i) (∏ i ∈ s, f i)

def w712283 : Prop := w656885 → w833065

def w038495 : Prop :=
  ∀ {σ : Type} (P : MvPolynomial σ ℤ) (t : σ → ℂ) (R : ℝ), 1 ≤ R → (∀ i, ‖t i‖ ≤ R) →
    ‖aeval t P‖ ≤ w661807 P * R ^ P.totalDegree

def w768024 : Prop :=
  ∀ (n M : ℕ) (P : MvPolynomial (Fin n) ℤ) (V : ℝ), (∀ i, P.degreeOf i < M) →
    (∀ z : Fin n → ℂ, (∀ i, z i ^ M = 1) → ‖aeval z P‖ ≤ V) → ∀ m, (|P.coeff m| : ℝ) ≤ V

def w561122 : Prop :=
  ∀ (n M : ℕ) (P : MvPolynomial (Fin n) ℤ) (V : ℝ), (∀ i, P.degreeOf i < M) →
    (∀ m, (|P.coeff m| : ℝ) ≤ V) → (w661807 P : ℝ) ≤ (M : ℝ) ^ n * V

def w493200 : Prop :=
  ∀ (n : ℕ) (P : MvPolynomial (Fin n) ℤ), P ≠ 0 →
    ∃ z : Fin n → ℤ, (∀ i, 0 ≤ z i ∧ z i ≤ P.totalDegree) ∧ MvPolynomial.eval z P ≠ 0

end w439130.w290523.w451509.v686540
