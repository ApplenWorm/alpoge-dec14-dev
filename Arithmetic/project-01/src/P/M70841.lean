module
public import P.M17961
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations

@[expose] public section

noncomputable section

universe u

namespace w439130.w611278.v100749

open MvPolynomial w768258

variable {ι : Type*} {B : Type*} [CommRing B] [Fintype ι]

def w768258.w078197 (C : w768258 ι B) (j : ℕ) (J : Finset ι) (d : ℤ) :
    Submodule B (Fin (C.rank j) → w529999 ι B) where
  carrier := {v | ∀ l, w964890 J (v l) ∧ w257541 (d - C.twist j l) (v l)}
  zero_mem' l := ⟨fun a ha => by simp at ha, fun a ha => by simp at ha⟩
  add_mem' {v w} w573381 hw l := by
    constructor
    · intro a ha i hi
      have ha' := Finsupp.support_add ha
      rcases Finset.mem_union.1 ha' with h | h
      · exact (w573381 l).1 a h i hi
      · exact (hw l).1 a h i hi
    · intro a ha
      have ha' := Finsupp.support_add ha
      rcases Finset.mem_union.1 ha' with h | h
      · exact (w573381 l).2 a h
      · exact (hw l).2 a h
  smul_mem' r v w573381 l := by
    constructor
    · intro a ha i hi
      exact (w573381 l).1 a (Finsupp.support_smul ha) i hi
    · intro a ha
      exact (w573381 l).2 a (Finsupp.support_smul ha)

abbrev w768258.w717844 (C : w768258 ι B) (J : Finset ι) (d : ℤ) :
    Type _ :=
  C.w078197 0 J d ⧸ (Submodule.map
    ((Matrix.mulVecLin ((C.diff 0).map (w663971 ι B))).restrictScalars B)
    (C.w078197 1 J d)).comap (C.w078197 0 J d).subtype

def w228068 : Prop :=
  ∀ (B : Type u) [CommRing B] (X : ℕ → Type u) [∀ p, AddCommGroup (X p)] [∀ p, Module B (X p)]
    (f : ∀ p, X p →ₗ[B] X (p + 1)) (r : ℕ), Function.Injective (f 0) →
    (∀ p, LinearMap.range (f p) = LinearMap.ker (f (p + 1))) →
    (∀ p, r < p → Subsingleton (X p)) → (∀ p, 1 ≤ p → Module.Flat B (X p)) →
    Module.Flat B (X 0)

def w176706 : Prop :=
  ∀ (ι B : Type u) [Fintype ι] [CommRing B] (C : w768258 ι B)
    (𝔞 : Ideal (MvPolynomial ι B)), (∀ k, C.twist 0 k = 0) →
    (∀ v : Fin (C.rank 0) → MvPolynomial ι B, (∃ u, (C.diff 0).mulVec u = v) ↔ ∀ k, v k ∈ 𝔞) →
    (∀ c, Module.Flat B (Localization.Away (Ideal.Quotient.mk 𝔞 (X c)))) →
    ∀ (J : Finset ι), J.Nonempty → ∀ d, Module.Flat B (C.w717844 J d)

def w490375 : Prop :=
  ∀ (ι B : Type u) [Fintype ι] [LinearOrder ι] [Nonempty ι] [CommRing B]
    (C : w768258 ι B) (m : ℤ), (∀ n ≤ Fintype.card ι, C.w063404 0 n m) →
    (∀ (J : Finset ι), J.Nonempty → Module.Flat B (C.w717844 J m)) →
    Module.Flat B (C.w582376 m)

def w702458 : Prop := w228068.{u} → w490375.{u}

def w735171 : Prop :=
  ∀ (ι B : Type u) [Fintype ι] [LinearOrder ι] [Nonempty ι] [CommRing B]
    (C : w768258 ι B) (𝔞 : Ideal (MvPolynomial ι B)) (d₀ : ℤ),
    (∀ k, C.twist 0 k = 0) →
    (∀ v : Fin (C.rank 0) → MvPolynomial ι B, (∃ u, (C.diff 0).mulVec u = v) ↔ ∀ k, v k ∈ 𝔞) →
    (∀ j, j + 2 ≤ Fintype.card ι → C.w219418 j d₀) →
    (∀ c, Module.Flat B (Localization.Away (Ideal.Quotient.mk 𝔞 (X c)))) →
    ∃ n₁ : ℤ, ∀ d, n₁ ≤ d → Module.Flat B (C.w582376 d)

end w439130.w611278.v100749
