module
public import P.M33885
public import P.M39175
public import P.M81803

@[expose] public section

noncomputable section

namespace w439130.w611278

open MvPolynomial

variable {g M : ℕ}

def w011706 (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ) (s t : ℂ) :
    w935068 g M ⊕ w935068 g M → ℂ :=
  Sum.elim (s • w453003 M τ) (t • fun c => w304546 M τ z c)

open Classical in
def w377082 (M : ℕ) (I : Option (Fin g) → w935068 g M)
    (x : w935068 g M ⊕ w935068 g M → ℂ) : ℂ :=
  if h : ∃ p : Matrix (Fin g) (Fin g) ℂ × (Fin g → ℂ) × ℂ × ℂ,
      w137641 p.1 ∧ x = w011706 M p.1 p.2.1 p.2.2.1 p.2.2.2 then
    h.choose.2.2.1 ^ 2 * h.choose.2.2.2 ^ (g + 1) *
      (w938599 M h.choose.1 h.choose.2.1 I / (2 * Real.pi * Complex.I) ^ g)
  else 0

def w802678 (g M : ℕ) : Set (w935068 g M ⊕ w935068 g M → ℂ) :=
  {x | x ∈ zeroLocus ℂ (w211493 g M) ∧
    (∃ T : Finset (w935068 g M), w699993 M T ∧
      eval (fun c => x (Sum.inl c)) (w787330 T) ≠ 0) ∧ ∃ c, x (Sum.inr c) ≠ 0}

def w882390 : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M →
    ∀ (I : Option (Fin g) → w935068 g M) (τ₁ τ₂ : Matrix (Fin g) (Fin g) ℂ)
      (z₁ z₂ : Fin g → ℂ) (s₁ t₁ s₂ t₂ : ℂ), w137641 τ₁ → w137641 τ₂ →
      w011706 M τ₁ z₁ s₁ t₁ = w011706 M τ₂ z₂ s₂ t₂ →
      s₁ ^ 2 * t₁ ^ (g + 1) * w938599 M τ₁ z₁ I = s₂ ^ 2 * t₂ ^ (g + 1) * w938599 M τ₂ z₂ I

def w536449 : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M →
    ∀ I : Option (Fin g) → w935068 g M,
      ContinuousOn (w377082 M I) (w802678 g M)

def w197130 : Prop :=
  ∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M →
    ∀ (τ : Matrix (Fin g) (Fin g) ℂ) (z₀ : Fin g → ℂ), w137641 τ →
      (∃ c, w304546 M τ z₀ c ≠ 0) →
      ∃ (d : ℕ) (𝒢 : w969611 (w935068 g M ⊕ w935068 g M) d)
        (h : MvPolynomial (w935068 g M ⊕ w935068 g M) ℂ),
        𝒢.v381033 (w211493 g M) h ∧
        (∀ x ∈ zeroLocus ℂ (w211493 g M), eval x h ≠ 0 → x ∈ w802678 g M) ∧
        eval (𝒢.v812463 (w200916 M τ z₀)) 𝒢.w739387 ≠ 0

def w628100 : Prop :=
  ∀ (ι : Type) [Fintype ι] (P : Ideal (MvPolynomial ι ℂ)) (h : MvPolynomial ι ℂ) (d : ℕ)
    (𝒢 : w969611 ι d), P.IsPrime → 𝒢.v381033 P h →
    ∀ (q : Polynomial (MvPolynomial ι ℂ)) (w : (ι → ℂ) → ℂ), q.Monic →
      (∀ x ∈ zeroLocus ℂ P, eval (𝒢.v812463 x) 𝒢.w739387 ≠ 0 →
        (q.map (MvPolynomial.eval x)).eval (w x) = 0) →
      ContinuousOn w {x | x ∈ zeroLocus ℂ P ∧ eval (𝒢.v812463 x) 𝒢.w739387 ≠ 0} →
      ∃ A B : MvPolynomial ι ℂ, B ∉ P ∧ ∀ x ∈ zeroLocus ℂ P, eval (𝒢.v812463 x) 𝒢.w739387 ≠ 0 →
        eval x B * w x = eval x A

def w473748 : Prop :=
  ∀ (ι : Type) [Fintype ι] (P : Ideal (MvPolynomial ι ℂ)) (h : MvPolynomial ι ℂ) (d : ℕ)
    (𝒢 : w969611 ι d), P.IsPrime → 𝒢.v381033 P h →
    ∀ (q : Polynomial (MvPolynomial ι ℂ)) (w : (ι → ℂ) → ℂ) (A B : MvPolynomial ι ℂ), q.Monic →
      (∀ x ∈ zeroLocus ℂ P, eval (𝒢.v812463 x) 𝒢.w739387 ≠ 0 →
        (q.map (MvPolynomial.eval x)).eval (w x) = 0) → B ∉ P →
      (∀ x ∈ zeroLocus ℂ P, eval (𝒢.v812463 x) 𝒢.w739387 ≠ 0 → eval x B * w x = eval x A) →
      ∃ (A' : MvPolynomial ι ℂ) (k : ℕ), ∀ x ∈ zeroLocus ℂ P, eval (𝒢.v812463 x) 𝒢.w739387 ≠ 0 →
        eval x B ≠ 0 → eval (𝒢.v812463 x) 𝒢.w739387 ^ k * w x = eval x A'

def w280551 : Prop :=
  ∀ (ι : Type) [Fintype ι] (P : Ideal (MvPolynomial ι ℂ)) (h : MvPolynomial ι ℂ) (d : ℕ)
    (𝒢 : w969611 ι d) (B : MvPolynomial ι ℂ), P.IsPrime → 𝒢.v381033 P h → B ∉ P →
      zeroLocus ℂ P ⊆ closure {x | x ∈ zeroLocus ℂ P ∧ eval (𝒢.v812463 x) 𝒢.w739387 ≠ 0 ∧ eval x B ≠ 0}

def w454185 : Prop :=
  ∀ g M : ℕ, 0 < M → (w211493 g M).IsPrime

def w217353 : Prop :=
  (∀ g : ℕ, ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M → w610492 g M) →
    w882390 → w536449 → w197130 →
    w628100 → w473748 → w454185 → w493425 →
    w944295 → w280551 → w446931 → w522669

end w439130.w611278
