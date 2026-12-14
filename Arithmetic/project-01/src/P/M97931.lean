module
public import P.M71376

@[expose] public section

noncomputable section

namespace w439130.w611278

open MvPolynomial MeasureTheory

variable {ι : Type}

def w361652 (P : Ideal (MvPolynomial ι ℂ)) : Set (ι → ℂ) :=
  {v | ∀ f ∈ P, eval v (homogeneousComponent f.totalDegree f) = 0}

def w045499 (P : Ideal (MvPolynomial ι ℂ)) {d : ℕ} (coord : Fin d → MvPolynomial ι ℂ) :
    Prop :=
  ∀ i, ∃ E : Polynomial (MvPolynomial (Fin d) ℂ), E.Monic ∧
    ∀ x ∈ zeroLocus ℂ P, w588340 E (fun j => eval x (coord j)) (x i) = 0

def w342930 : Prop :=
  ∀ (ι : Type) [Fintype ι] (P : Ideal (MvPolynomial ι ℂ)) (d : ℕ) (a : Fin d → ι → ℂ),
    (∀ v ∈ w361652 P, (∀ j, ∑ i, a j i * v i = 0) → v = 0) →
      w045499 P (w316795 a)

def w618827 : Prop :=
  ∀ (ι : Type) [Fintype ι] (P : Ideal (MvPolynomial ι ℂ)) (h : MvPolynomial ι ℂ) (d : ℕ)
    (𝒢 : w969611 ι d), P.IsPrime → 𝒢.v381033 P h →
      ∀ᵐ a : Fin d → ι → ℂ, ∀ v ∈ w361652 P, (∀ j, ∑ i, a j i * v i = 0) → v = 0

def w994652 : Prop :=
  ∀ (ι : Type) [Fintype ι] (P : Ideal (MvPolynomial ι ℂ)) (h : MvPolynomial ι ℂ) (d : ℕ)
    (𝒢 : w969611 ι d) (coord : Fin d → MvPolynomial ι ℂ), P.IsPrime →
    𝒢.v381033 P h → w045499 P coord →
      ∀ R : MvPolynomial (Fin d) ℂ, R ≠ 0 → aeval coord R ∉ P

def w069286 : Prop :=
  w342930 → w618827 → w994652 → w955140

end w439130.w611278
