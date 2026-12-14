module
public import P.M60257
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

@[expose] public section

noncomputable section

namespace w439130.w611278

open MvPolynomial MeasureTheory

variable {ι : Type} {d : ℕ}

def w316795 [Fintype ι] (a : Fin d → ι → ℂ) : Fin d → MvPolynomial ι ℂ :=
  fun j => ∑ i, C (a j i) * X i

def w461471 (P : Ideal (MvPolynomial ι ℂ)) (coord : Fin d → MvPolynomial ι ℂ)
    (s : Fin d → ℂ) : Set (ι → ℂ) :=
  {x | x ∈ zeroLocus ℂ P ∧ ∀ j, eval x (coord j) = s j}

def w172357 (P : Ideal (MvPolynomial ι ℂ)) (coord : Fin d → MvPolynomial ι ℂ)
    (x : ι → ℂ) : Prop :=
  ∃ O ∈ nhds x, Set.InjOn (fun y j => eval y (coord j)) (zeroLocus ℂ P ∩ O)

def w796906 (P : Ideal (MvPolynomial ι ℂ)) (coord : Fin d → MvPolynomial ι ℂ) : Prop :=
  (∀ R : MvPolynomial (Fin d) ℂ, R ≠ 0 → aeval coord R ∉ P) ∧
    ∀ i, ∃ E : Polynomial (MvPolynomial (Fin d) ℂ), E.Monic ∧
      ∀ x ∈ zeroLocus ℂ P, w588340 E (fun j => eval x (coord j)) (x i) = 0

def w892848 : Prop :=
  ∀ (ι : Type) [Fintype ι] (P : Ideal (MvPolynomial ι ℂ)), P.IsPrime →
    ∀ (h : MvPolynomial ι ℂ) (d : ℕ) (coord : Fin d → MvPolynomial ι ℂ) (sep : MvPolynomial ι ℂ)
      (p : ι → ℂ), w796906 P coord → p ∈ zeroLocus ℂ P →
      (∀ x ∈ w461471 P coord (fun j => eval p (coord j)), eval x h ≠ 0) →
      Set.InjOn (fun x => eval x sep) (w461471 P coord (fun j => eval p (coord j))) →
      (∀ᶠ s in nhds (fun j => eval p (coord j)), (w461471 P coord s).ncard ≤
        (w461471 P coord (fun j => eval p (coord j))).ncard) →
      ∃ 𝒢 : w969611 ι d, 𝒢.coord = coord ∧ 𝒢.sep = sep ∧ 𝒢.v381033 P h ∧
        eval (𝒢.v812463 p) 𝒢.w739387 ≠ 0

def w404445 : Prop :=
  ∀ (ι : Type) [Fintype ι] (P : Ideal (MvPolynomial ι ℂ)) (d : ℕ)
    (coord : Fin d → MvPolynomial ι ℂ) (p : ι → ℂ), w796906 P coord →
    p ∈ zeroLocus ℂ P →
    (∀ x ∈ w461471 P coord (fun j => eval p (coord j)), w172357 P coord x) →
      ∀ᶠ s in nhds (fun j => eval p (coord j)), (w461471 P coord s).ncard ≤
        (w461471 P coord (fun j => eval p (coord j))).ncard

def w365381 : Prop :=
  ∀ (ι : Type) [Fintype ι] (P : Ideal (MvPolynomial ι ℂ)) (h : MvPolynomial ι ℂ) (d : ℕ)
    (𝒢 : w969611 ι d), P.IsPrime → 𝒢.v381033 P h →
    ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
      (Φ : E → ι → ℂ) (V : Set E) (w₀ : E), IsOpen V → w₀ ∈ V → ContDiffOn ℂ 1 Φ V →
      Function.Injective (fderiv ℂ Φ w₀) → (∀ w ∈ V, Φ w ∈ zeroLocus ℂ P) →
      (∀ U ∈ nhds w₀, ∃ O ∈ nhds (Φ w₀), zeroLocus ℂ P ∩ O ⊆ Φ '' U) →
        Module.finrank ℂ E ≤ d

def w955140 : Prop :=
  ∀ (ι : Type) [Fintype ι] (P : Ideal (MvPolynomial ι ℂ)) (h : MvPolynomial ι ℂ) (d : ℕ)
    (𝒢 : w969611 ι d), P.IsPrime → 𝒢.v381033 P h →
      ∀ᵐ a : Fin d → ι → ℂ, w796906 P (w316795 a)

def w317208 : Prop :=
  ∀ (ι : Type) [Fintype ι] (P : Ideal (MvPolynomial ι ℂ)) (h : MvPolynomial ι ℂ) (d : ℕ)
    (𝒢 : w969611 ι d), P.IsPrime → 𝒢.v381033 P h →
    ∀ (g : MvPolynomial ι ℂ) (p : ι → ℂ), g ∉ P → ∀ᵐ a : Fin d → ι → ℂ,
      ∀ x ∈ w461471 P (w316795 a) (fun j => eval p (w316795 a j)), eval x g = 0 →
        x = p

def w751103 : Prop :=
  ∀ (ι : Type) [Fintype ι] (P : Ideal (MvPolynomial ι ℂ)) (h : MvPolynomial ι ℂ) (d : ℕ)
    (𝒢 : w969611 ι d), P.IsPrime → 𝒢.v381033 P h → ∀ p : ι → ℂ,
      ∀ᵐ a : Fin d → ι → ℂ, ∀ q ∈ w461471 P (w316795 a) (fun j => eval p (w316795 a j)),
        q ≠ p → eval (𝒢.v812463 q) 𝒢.w739387 ≠ 0 → w172357 P (w316795 a) q

def w723302 : Prop :=
  ∀ (ι : Type) [Fintype ι] (P : Ideal (MvPolynomial ι ℂ)) (d : ℕ)
    (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (Φ : E → ι → ℂ) (V : Set E) (w₀ : E), IsOpen V → w₀ ∈ V → ContDiffOn ℂ 1 Φ V →
      Function.Injective (fderiv ℂ Φ w₀) → (∀ w ∈ V, Φ w ∈ zeroLocus ℂ P) →
      (∀ U ∈ nhds w₀, ∃ O ∈ nhds (Φ w₀), zeroLocus ℂ P ∩ O ⊆ Φ '' U) →
      Module.finrank ℂ E ≤ d →
        ∀ᵐ a : Fin d → ι → ℂ, w172357 P (w316795 a) (Φ w₀)

def w016411 : Prop :=
  w221952 → w892848 → w404445 →
    w365381 → w955140 → w317208 → w751103 →
    w723302 → w411949

end w439130.w611278
