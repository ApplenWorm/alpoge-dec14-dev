import P.M06805

noncomputable section

open NumberField Module Filter IntermediateField
open scoped LaurentSeries

namespace w439130.w705092.Field.w084354
open w541206 w541206.v476208
open w738162 (w060579)

def w778095 {k K : Type} [Field k] [Field K] [Algebra k K] (j : K →ₐ[k] k⸨X⸩) (A : Subalgebra k k⸨X⸩) : Prop :=
  A ≤ j.range ∧ ∀ f, ∃ c ∈ A, c ≠ 0 ∧ c * j f ∈ A

def v494048 : Prop := ∀ (k K : Type) [Field k] [PerfectField k] [Field K] [Algebra k K] (φ : K), Transcendental k φ →
  FiniteDimensional k⟮φ⟯ K → ∃ c : ℤ, ∀ m : ℕ, |(finrank k (w146028 k φ m) : ℤ) - m * finrank k⟮φ⟯ K| ≤ c

def w817281 : Prop := ∀ (k : Type) [Field k] (g d : ℕ) (A : Subalgebra k k⸨X⸩) (I : Ideal A) (W : Submodule k A),
  w060579 g A → I ≠ ⊥ → (∀ f, f ∈ W ↔ f ∈ I ∧ -(d : ℤ) ≤ f.1.order) → finrank k (A ⧸ I) + 3 * g ≤ d →
    finrank k W + g + finrank k (A ⧸ I) = d + 1

def v209832 : Prop := ∀ (k K : Type) [Field k] [PerfectField k] [Field K] [Algebra k K] (g : ℕ) (j : K →ₐ[k] k⸨X⸩)
  (A : Subalgebra k k⸨X⸩), w060579 g A → IsIntegrallyClosed A → w778095 j A →
    w782387 k K g ∧ (∃ t, (j t).order = 1) ∧ w801563 j = A

def w998960 : Prop := ∀ (F : Type) [Field F] [NumberField F] (g : ℕ) (A : Subalgebra F F⸨X⸩), 0 < g → w742906 g A →
  ∃ (K : Type) (_ : Field K) (_ : Algebra F K) (j : K →ₐ[F] F⸨X⸩), w782387 F K g ∧ (∃ t, (j t).order = 1) ∧
    w801563 j = A ∧ ∀ w : FinitePlace F, w060234 g A w.1 → w130293 K g w.1

def w695735 : Prop := v251379 → v494048

def w724299 : Prop := v174840 → w817281

def w302292 : Prop := v174840 → v251379 → w110534 → v494048 → w817281 → v209832

structure w836271 : Prop where
  slope : w695735
  w379324 : w724299
  w199792 : w302292

theorem w836271.top (s : w836271) (c : v174840) (l : v251379) (p : w110534) :
    v209832 := by
  have slope := s.slope l
  have w379324 := s.w379324 c
  have w199792 := s.w199792 c l p slope w379324
  exact w199792

end w439130.w705092.Field.w084354
