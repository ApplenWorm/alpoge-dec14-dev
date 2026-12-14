module
public import P.M95527

@[expose] public section

noncomputable section
namespace w439130.w250134
open w357961 w357961.w560388.w846893 MvPolynomial NumberField Module w351061
open w439130.v896959 (w168457 w627752)

def w604488 {ι S : Type} [CommRing S] (I : Ideal (MvPolynomial ι ℤ)) (x : ι → S) : Prop := ∀ g ∈ I, aeval x g = 0

def w136331 {F φ : Type} [Field F] [NumberField F] (β : φ → F) (a : InfinitePlace F → φ) (b : FinitePlace F → φ) :
    ℝ := -(∑ v : InfinitePlace F, v.mult * Real.log (v (β (a v))) + ∑ᶠ w : FinitePlace F, Real.log (w (β (b w))))

def w011551 {ι ζ φ : Type} (p : ℕ) [Fact p.Prime] (z : φ → ζ → ι) (β : φ → ι)
    (R : φ → v129527 (w080701.w702044 p) fun _ : ζ => 2) (x : w300491 p ι (w080701.w702044 p)) (f : φ) : w080701.w702044 p :=
  (x (β f)).coeff 0 ^ p * ev (w080701.w702044 p) _ (fun i => x (z f i)) (R f)

def w129244 {ι ζ φ : Type} (I : Ideal (MvPolynomial ι ℤ)) (z : φ → ζ → ι) (β : φ → ι) (k : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], k < p → ∀ x₀ : w300491 p ι (w080701.w702044 p), w604488 I x₀ → (∀ f, (x₀ (β f)).coeff 0 ≠ 0) →
    ∃ R : φ → v129527 (w080701.w702044 p) fun _ : ζ => 2, (∀ f, R f ∈ w271546 p _ _ 1 k) ∧ (∀ f, w011551 p z β R x₀ f ≠ 0) ∧
      ∀ x : w300491 p ι (w080701.w702044 p), w604488 I x → (∀ f, (x (β f)).coeff 0 ≠ 0) → ∀ f f', w011551 p z β R x f = w011551 p z β R x f'

def w162056 : Prop :=
  ∀ (ι ζ φ : Type) [Fintype ι] [Fintype ζ] [Fintype φ] (I : Ideal (MvPolynomial ι ℤ)) (z : φ → ζ → ι) (β : φ → ι)
    (k : ℕ), w129244 I z β k → ∀ (d : ℕ), ∀ δ > (0 : ℝ), ∀ C : ℝ, ∃ ρ > (0 : ℝ),
    ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
      ∀ (J : ℝ) (t : ι → F) (a : InfinitePlace F → φ) (b : FinitePlace F → φ), w627752 F ≤ ρ * J → w604488 I t →
        (∀ l, ht (t l) ≤ C * J) → (∀ f, t (β f) ≠ 0) → (∀ (w : FinitePlace F) i, w (t (z (b w) i)) ≤ 1) →
        (∀ (v : InfinitePlace F) i, v (t (z (a v) i)) ≤ Real.exp (ρ * J)) →
        w136331 (fun f => t (β f)) a b < δ * J

def w410297 {ι ι' : Type} (I : Ideal (MvPolynomial (ι ⊕ ι') ℤ)) : Prop :=
  ∀ (K : Type) [Field K] (x : ι ⊕ ι' → K), w604488 I x →
    ∀ l, x (.inr l) ∈ Subfield.closure (Set.range fun i => x (.inl i))

def w425203 {ι ι' : Type} (I : Ideal (MvPolynomial (ι ⊕ ι') ℤ)) (u : ι) (k : ℕ) (τ : ι → ℝ) (γ : ℝ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], k < p → ∀ x₀ : w300491 p (ι ⊕ ι') (w080701.w702044 p), w604488 I x₀ →
    ∃ P R : v129527 (w080701.w702044 p) fun _ : ι => 2, P ∈ w271546 p _ _ τ γ ∧ P ∈ w271546 p _ _ 1 k ∧ R ∈ w271546 p _ _ 1 k ∧
      ev (w080701.w702044 p) _ (fun l => x₀ (.inl l)) P ≠ 0 ∧
      ∀ x : w300491 p (ι ⊕ ι') (w080701.w702044 p), w604488 I x →
        ev (w080701.w702044 p) _ (fun l => x (.inl l)) P =
          (x (.inl u)).coeff 0 ^ p * ev (w080701.w702044 p) _ (fun l => x (.inl l)) R

def w201671 : Prop :=
  ∀ (ι ι' : Type) [Fintype ι] [Fintype ι'] (I : Ideal (MvPolynomial (ι ⊕ ι') ℤ)) (u : ι) (k d : ℕ), 0 < k →
    w410297 I → ∃ ρ > (0 : ℝ), ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F = d →
      ∀ (J γ : ℝ) (x : ι → 𝓞 F) (t : ι' → F) (τ : ι → ℝ), w627752 F ≤ ρ * J →
        w604488 I (Sum.elim (fun l => (x l : F)) t) → (∀ l, w168457 (x l) ≤ τ l * J ∧ τ l ≤ k) → 0 ≤ γ →
        w425203 I u k τ γ → v023688 (Algebra.norm ℤ (x u)) < (d * γ + 1 / k) * J

end w439130.w250134
