import P.M14867

noncomputable section

open NumberField Height Module Filter IntermediateField
open scoped LaurentSeries

namespace w439130.w705092

section
variable (k : Type) {K : Type} [Field k] [Field K] [Algebra k K]

def w146028 (φ : K) (m : ℕ) : Submodule k K := Submodule.span k
  {f | IsIntegral (Algebra.adjoin k {φ}) f ∧ IsIntegral (Algebra.adjoin k {φ⁻¹}) (f / φ ^ m)}

variable (K) in
def w782387 (g : ℕ) : Prop := (∃ φ, φ ∉ (algebraMap k K).range) ∧ ∀ φ ∉ (algebraMap k K).range, Transcendental k φ ∧
  FiniteDimensional k⟮φ⟯ K ∧ ∀ᶠ m in atTop, finrank k (w146028 k φ m) + g = m * finrank k⟮φ⟯ K + 1

variable {k}

def w801563 (j : K →ₐ[k] k⸨X⸩) : Subalgebra k k⸨X⸩ := Algebra.adjoin k
  (j '' {f | ∀ P : ValuationSubring K, (∀ a, algebraMap k K a ∈ P) → (∃ y ∈ P, (j y).order < 0) → f ∈ P})

variable (K) in
def w130293 (g : ℕ) (w : AbsoluteValue k ℝ) : Prop := ∃ (V : ValuationSubring K) (κ L : Type) (_ : Field κ)
  (_ : Field L) (_ : Algebra κ L) (ρ : V →+* L) (φ : V), (∀ a, algebraMap k K a ∈ V ↔ w a ≤ 1) ∧ Function.Surjective ρ ∧
    ρ '' {f | f.1 ∈ (algebraMap k K).range} = (algebraMap κ L).range ∧ w782387 κ L g ∧
    ρ φ ∉ (algebraMap κ L).range ∧ finrank κ⟮ρ φ⟯ L = finrank k⟮φ.1⟯ K

end

def w831770 {F : Type} [Field F] [NumberField F] (m : ℕ) (A : Subalgebra F F⸨X⸩) (h : ℝ) : Prop := ∀ (n : ℕ)
  (η : Fin n → F⸨X⸩) (a : InfinitePlace F → Fˣ) (b : FinitePlace F → Fˣ), (∀ i, w183589 m A (η i)) →
  (∃ i, (η i).coeff 0 ≠ 0) → (∀ i σ, w681354 m A ((a (InfinitePlace.mk σ) : F) • η i) σ) →
  (∀ i v, w947869 m A ((b v : F) • η i) v.1) → {v : FinitePlace F | v (b v) ≠ 1}.Finite →
    logHeight (fun i => (η i).coeff 0) + (∑ v : InfinitePlace F, v.mult * Real.log (v (a v)) +
      ∑ᶠ v : FinitePlace F, Real.log (v (b v))) ≤ h

def w951758 (g r : ℕ) (ε B : ℝ) : Prop := ∀ (F E K : Type) [Field F] [NumberField F] [Field E] [NumberField E]
  [Algebra F E] [Field K] [Algebra F K] (j : K →ₐ[F] F⸨X⸩) (S : Finset (FinitePlace F)), finrank ℚ F ≤ r →
  w782387 F K g → (∃ t, (j t).order = 1) → (∀ w ∉ S, w130293 K g w.1) → ∀ m : ℕ, 0 < m →
    w831770 m (v973109 (w801563 j) E) (m * finrank F E *
      ((1 + ε) * (w563039 (S : Set (FinitePlace F)) + Real.log |(NumberField.discr F : ℝ)|) + B))

end w439130.w705092
