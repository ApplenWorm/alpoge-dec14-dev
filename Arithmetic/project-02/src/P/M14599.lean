import P.M14867
import P.M74981

noncomputable section

open NumberField Module
open scoped LaurentSeries

namespace w439130.w705092

variable {F E : Type} [Field F] [Field E] [Algebra F E] {n : ℕ} {A : Subalgebra F F⸨X⸩}

def w939771 (m : ℕ) (χ : Fin n → A →ₐ[F] F) (η : F⸨X⸩) : Prop := (∀ k < 0, η.coeff k = 0) ∧ ∃ N : ℕ, ∀ c : A,
  (∀ i, χ i c = 0) →
    c.1 ^ N * η ∈ Submodule.span A (Set.range fun a : Fin m → A => ∏ i, LaurentSeries.derivative F (a i).1)

def w375980 [NumberField F] (m : ℕ) (χ : Fin n → A →ₐ[F] F) (h : ℝ) : Prop :=
  ∀ (η : InfinitePlace F → F⸨X⸩) (θ : FinitePlace F → F⸨X⸩),
    (∀ v, w939771 m χ (η v) ∧ (η v).coeff 0 ≠ 0 ∧ ∀ σ, InfinitePlace.mk σ = v → w681354 m A (η v) σ) →
    (∀ v, w939771 m χ (θ v) ∧ (θ v).coeff 0 ≠ 0 ∧ w947869 m A (θ v) v.1) →
    {v : FinitePlace F | v ((θ v).coeff 0) ≠ 1}.Finite →
      ∑ v : InfinitePlace F, v.mult * Real.log (v ((η v).coeff 0)) +
        ∑ᶠ v : FinitePlace F, Real.log (v ((θ v).coeff 0)) ≤ h

def w262729 (χ : Fin n → A →ₐ[F] F) (χ' : Fin n → v973109 A E →ₐ[E] E) : Prop :=
  ∀ i (a : A) (a' : v973109 A E), a'.1 = a.1.map (algebraMap F E) → χ' i a' = algebraMap F E (χ i a)

def w602307 (g n r : ℕ) (ε B : ℝ) : Prop := ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E]
  [Algebra F E], finrank ℚ F ≤ r → ∀ (A : Subalgebra F F⸨X⸩) (χ : Fin n → A →ₐ[F] F) (S : Finset (FinitePlace F)),
  w742906 g A → Function.Injective χ → (∀ w ∉ S, w188439 g χ w.1) →
    ∃ χ' : Fin n → v973109 A E →ₐ[E] E, w262729 χ χ' ∧ ∀ m : ℕ, 0 < m → w375980 m χ' (m * finrank F E *
      ((1 + ε) * (w563039 (S : Set (FinitePlace F)) + Real.log |(NumberField.discr F : ℝ)|) + B))

end w439130.w705092
