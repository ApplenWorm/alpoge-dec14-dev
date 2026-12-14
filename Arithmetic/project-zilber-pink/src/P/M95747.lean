module
public import P.M71376

@[expose] public section

noncomputable section

namespace w439130.w611278

open MvPolynomial MeasureTheory

variable {ι : Type} {d : ℕ}

def w633099 (coord : Fin d → MvPolynomial ι ℂ)
    (E : ι → Polynomial (MvPolynomial (Fin d) ℂ)) (N : MvPolynomial (Fin d) ℂ) : Set (ι → ℂ) :=
  {x | (∀ i, w588340 (E i) (fun j => eval x (coord j)) (x i) = 0) ∧
    eval (fun j => eval x (coord j)) N = 0}

def w820649 [Fintype ι] (b : Fin d → ι → ℂ) (p : ι → ℂ) (i₀ : ι) (x : ι → ℂ) : Fin d → ℂ :=
  fun j => -(∑ i, b j i * (x i - p i)) / (x i₀ - p i₀)

def w782060 : Prop :=
  ∀ (ι : Type) [Fintype ι] (P : Ideal (MvPolynomial ι ℂ)) (h : MvPolynomial ι ℂ) (d : ℕ)
    (𝒢 : w969611 ι d), P.IsPrime → 𝒢.v381033 P h →
    ∀ g : MvPolynomial ι ℂ, g ∉ P → ∃ N : MvPolynomial (Fin d) ℂ, N ≠ 0 ∧
      ∀ x ∈ zeroLocus ℂ P, eval x g = 0 → eval (𝒢.v812463 x) N = 0

def w709970 : Prop :=
  ∀ (ι : Type) [Fintype ι] (d : ℕ) (coord : Fin d → MvPolynomial ι ℂ)
    (E : ι → Polynomial (MvPolynomial (Fin d) ℂ)) (N : MvPolynomial (Fin d) ℂ), (∀ i, (E i).Monic) →
    N ≠ 0 → ∀ (p : ι → ℂ) (i₀ : ι) (b : Fin d → ι → ℂ), ∃ R : MvPolynomial (Fin d) ℂ, R ≠ 0 ∧
      ∀ x ∈ w633099 coord E N, x i₀ ≠ p i₀ → eval (w820649 b p i₀ x) R = 0

def w915568 : Prop :=
  ∀ (ι : Type) [Fintype ι] (d : ℕ) (S : Set (ι → ℂ)) (p : ι → ℂ), IsClosed S →
    (∀ (i₀ : ι) (b : Fin d → ι → ℂ), ∃ R : MvPolynomial (Fin d) ℂ, R ≠ 0 ∧
      ∀ x ∈ S, x i₀ ≠ p i₀ → eval (w820649 b p i₀ x) R = 0) →
    ∀ᵐ a : Fin d → ι → ℂ, ∀ x ∈ S, (∀ j, eval x (w316795 a j) = eval p (w316795 a j)) →
      x = p

def w802404 : Prop :=
  ∀ (ι : Type) [Fintype ι] (d : ℕ) (coord : Fin d → MvPolynomial ι ℂ)
    (E : ι → Polynomial (MvPolynomial (Fin d) ℂ)) (N : MvPolynomial (Fin d) ℂ), (∀ i, (E i).Monic) →
    N ≠ 0 → ∀ p : ι → ℂ, ∀ᵐ a : Fin d → ι → ℂ, ∀ x ∈ w633099 coord E N,
      (∀ j, eval x (w316795 a j) = eval p (w316795 a j)) → x = p

def w949331 : Prop :=
  w915568 → w709970 →
    w802404

def w017007 : Prop :=
  w782060 → w802404 → w317208

end w439130.w611278
