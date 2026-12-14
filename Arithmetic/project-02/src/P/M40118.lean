import P.M84763

noncomputable section

open NumberField Module
open scoped LaurentSeries

namespace w439130.w705092

variable {F E : Type} [Field F] [Field E] [Algebra F E]

def w742906 (g : ℕ) (A : Subalgebra F F⸨X⸩) : Prop :=
  Algebra.Smooth F A ∧ (∀ f ∈ A, f.order ≤ 0) ∧ {k : ℕ | ∀ f ∈ A, f.order ≠ -k}.encard = g

def w374000 (g : ℕ) {A : Subalgebra F F⸨X⸩} (v : AbsoluteValue E ℝ) (ι : A →ₐ[F] E⸨X⸩) (μ : E) : Prop := μ ≠ 0 ∧
  (∀ f : A, (ι f).order = f.1.order ∧ (ι f).leadingCoeff = μ ^ f.1.order * algebraMap F E f.1.leadingCoeff) ∧
  ∀ k ∈ Set.Icc (2 * g) (4 * g), ∃ f ∈ Submodule.span E (Set.range ι),
    f.order = -(k : ℤ) ∧ f.leadingCoeff = 1 ∧ ∀ n, v (f.coeff n) ≤ 1

def w060234 (g : ℕ) (A : Subalgebra F F⸨X⸩) (w : AbsoluteValue F ℝ) : Prop :=
  ∃ (ι : A →ₐ[F] F⸨X⸩) (μ : F) (O : Subring F) (B : Subalgebra O A), w374000 g w ι μ ∧ (∀ a, a ∈ O ↔ w a ≤ 1) ∧
    (∀ f, f ∈ B ↔ ∀ n, w ((ι f).coeff n) ≤ 1) ∧ Submodule.span F (B : Set A) = ⊤ ∧ Algebra.Smooth O B

def w493557 (g : ℕ) (A : Subalgebra F F⸨X⸩) (h : ℝ) : Prop := ∃ (E : Type) (_ : Field E) (_ : NumberField E)
  (_ : Algebra F E) (μ : InfinitePlace E → E) (ν : FinitePlace E → E),
    (∀ v, ∃ ι : A →ₐ[F] E⸨X⸩, w374000 g v.1 ι (μ v)) ∧ (∀ v, ∃ ι : A →ₐ[F] E⸨X⸩, w374000 g v.1 ι (ν v)) ∧
    {v : FinitePlace E | v (ν v) ≠ 1}.Finite ∧
    -(∑ v : InfinitePlace E, v.mult * Real.log (v (μ v)) + ∑ᶠ v : FinitePlace E, Real.log (v (ν v))) ≤ finrank F E * h

def w803467 (g r : ℕ) (ε B : ℝ) : Prop := ∀ (F : Type) [Field F] [NumberField F], finrank ℚ F ≤ r →
  ∀ (A : Subalgebra F F⸨X⸩) (S : Finset (FinitePlace F)), w742906 g A → (∀ w ∉ S, w060234 g A w.1) →
    w493557 g A ((1 + ε) * (w563039 (S : Set (FinitePlace F)) + Real.log |(NumberField.discr F : ℝ)|) + B)

def w064392 : Prop := ∀ g r : ℕ, 0 < g → ∀ ε > (0 : ℝ), ∃ B : ℝ, w803467 g r ε B

end w439130.w705092
