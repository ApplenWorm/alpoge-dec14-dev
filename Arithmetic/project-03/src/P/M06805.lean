import P.M37681
import P.M49747
import P.M16617

noncomputable section

open NumberField Module Filter IntermediateField
open scoped LaurentSeries

namespace w439130.w705092.Field
open w541206 w541206.v476208
open w738162 (w060579)
open v746865 (w920195)

def w096939 {k K : Type} [Field k] [Field K] [Algebra k K] (j : K →ₐ[k] k⸨X⸩) (f : K) : Prop :=
  ∀ P : ValuationSubring K, (∀ a, algebraMap k K a ∈ P) → (∃ y ∈ P, (j y).order < 0) → f ∈ P

def w699490 (P : ∀ {k K : Type} [Field k] [Field K] [Algebra k K], ℕ → (K →ₐ[k] k⸨X⸩) → Prop) : Prop :=
  ∀ (k K : Type) [Field k] [PerfectField k] [Field K] [Algebra k K] (g : ℕ) (j : K →ₐ[k] k⸨X⸩), w782387 k K g →
    (∃ t, (j t).order = 1) → P g j

def v251379 : Prop := ∀ (k K : Type) [Field k] [PerfectField k] [Field K] [Algebra k K] (φ : K), Transcendental k φ →
  FiniteDimensional k⟮φ⟯ K → Module.Finite (Algebra.adjoin k {φ}) (integralClosure (Algebra.adjoin k {φ}) K) ∧
    IsDedekindDomain (integralClosure (Algebra.adjoin k {φ}) K) ∧
    (∀ f : K, ∃ c ∈ Algebra.adjoin k {φ}, c ≠ 0 ∧ IsIntegral (Algebra.adjoin k {φ}) (c * f)) ∧
    (∀ m f, f ∈ w146028 k φ m ↔ IsIntegral (Algebra.adjoin k {φ}) f ∧ IsIntegral (Algebra.adjoin k {φ⁻¹}) (f / φ ^ m)) ∧
    ∀ f : K, IsIntegral (Algebra.adjoin k {φ}) f → ∀ᶠ m in atTop, f ∈ w146028 k φ m

def w110534 : Prop := w699490 fun {k K} _ _ _ _ j => (∀ y, y ∈ w801563 j ↔ ∃ f, w096939 j f ∧ j f = y) ∧
  ∀ P : ValuationSubring K, (∀ a, algebraMap k K a ∈ P) → (∀ y ∈ P, 0 ≤ (j y).order) → ∀ y, 0 ≤ (j y).order → y ∈ P

def w279371 : Prop := w699490 fun _ j => ∃ y, w096939 j y ∧ (j y).order < 0

def v286846 : Prop := w699490 fun g j => w060579 g (w801563 j) ∧ IsIntegrallyClosed (w801563 j) ∧
  ∀ f, ∃ c ≠ 0, w096939 j c ∧ w096939 j (c * f)

def v775441 : Prop := ∀ (k : Type) [Field k] [PerfectField k] (g : ℕ) (C : w569116 k g), C.v225906 →
  IsIntegrallyClosed C.ring → C.w184541 fun _ : Unit => 1

structure v760493 (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K] (g : ℕ) : Type 1 where
  w : FinitePlace F
  O : Subring F
  V : ValuationSubring K
  κ : Type
  L : Type
  [small : Field κ]
  [w865349 : Field L]
  [algebra : Algebra κ L]
  ρ : V →+* L
  φ : V
  mem : ∀ a, (a ∈ O ↔ w a ≤ 1) ∧ (algebraMap F K a ∈ V ↔ w a ≤ 1)
  w069986 : Function.Surjective ρ
  constants : ρ '' {f | f.1 ∈ (algebraMap F K).range} = (algebraMap κ L).range
  w236986 : w782387 F K g ∧ w782387 κ L g
  regular : ρ φ ∉ (algebraMap κ L).range ∧ finrank κ⟮ρ φ⟯ L = finrank F⟮φ.1⟯ K

attribute [instance] v760493.small v760493.w865349 v760493.algebra

def w205256 (P : ∀ {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {g : ℕ}, v760493 F K g → Prop) :
    Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K] (g : ℕ) (D : v760493 F K g), P D

def v703907 : Prop := w205256 fun {F K} _ _ _ _ _ D => Finite D.κ ∧ (∀ f, D.ρ f = 0 ↔ D.V.valuation f.1 < 1) ∧
  (∀ f : K, ∃ a, D.V.valuation f = D.V.valuation (algebraMap F K a)) ∧ ∀ ψ ∈ ({D.φ.1, D.φ.1⁻¹} : Set K),
    Module.Finite (Algebra.adjoin D.O {ψ}) (integralClosure (Algebra.adjoin D.O {ψ}) K) ∧
      ∀ f : K, IsIntegral (Algebra.adjoin D.O {ψ}) f ↔ f ∈ D.V ∧ IsIntegral (Algebra.adjoin F {ψ}) f

def v208295 : Prop := w205256 fun {F K} _ _ _ _ _ D => ∀ W : Submodule F K, FiniteDimensional F W →
  ∃ W' : Submodule D.κ D.L, (W' : Set D.L) = D.ρ '' {f | f.1 ∈ W} ∧ finrank D.κ W' = finrank F W

def w446596 : Prop := w205256 fun D => ∀ y : D.L, IsIntegral (Algebra.adjoin D.κ {D.ρ D.φ}) y ↔
  ∃ f : D.V, IsIntegral (Algebra.adjoin D.O {D.φ.1}) f.1 ∧ D.ρ f = y

def v760493.v219161 {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K] {g : ℕ} (D : v760493 F K g)
    (j : K →ₐ[F] F⸨X⸩) : Prop := (∃ t, (j t).order = 1) ∧ 0 ≤ (j D.φ.1).order ∧ (j D.φ.1).coeff 0 ∈ D.O

def v384566 : Prop := w205256 fun {_ K} _ _ _ _ _ D => ∀ j, D.v219161 j → ∃ s u : K,
  IsIntegral (Algebra.adjoin D.O {D.φ.1}) s ∧ IsIntegral (Algebra.adjoin D.O {D.φ.1}) u ∧ (j s).order = 1 ∧
    D.V.valuation s = 1 ∧ D.w ((j u).coeff 0) = 1 ∧ ∀ f : K, IsIntegral (Algebra.adjoin D.O {D.φ.1}) f →
      0 ≤ (j f).order ∧ (j f).coeff 0 ∈ D.O ∧ ((j f).coeff 0 = 0 → IsIntegral (Algebra.adjoin D.O {D.φ.1}) (u * f / s))

def v413340 : Prop := w205256 fun {F _} _ _ _ _ _ D => ∀ j, D.v219161 j → ∃ (μ : Fˣ) (Φ : F⸨X⸩ ≃ₐ[F] F⸨X⸩)
  (τ : D.O →+* D.κ) (j' : D.L →ₐ[D.κ] D.κ⸨X⸩), w575226 μ Φ ∧ Function.Surjective τ ∧ (∃ t, (j' t).order = 1) ∧
    ∀ f : D.V, w096939 j f.1 → w096939 j' (D.ρ f) ∧ ∃ y : D.O⸨X⸩, y.map D.O.subtype = Φ (j f.1) ∧ y.map τ = j' (D.ρ f)

def v827334 : Prop := w205256 fun {F _} _ _ _ _ {g} D => ∀ j, 0 < g → D.v219161 j → ∃ (C : w569116 D.O g) (μ : Fˣ)
  (Φ : F⸨X⸩ ≃ₐ[F] F⸨X⸩), C.v225906 ∧ (C.w184541 fun _ : Unit => 1) ∧ w575226 μ Φ ∧
    (w801563 j).map (Φ : F⸨X⸩ →ₐ[F] F⸨X⸩) = (C.map D.O.subtype).ring

def w170950 : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K] (g : ℕ) (j : K →ₐ[F] F⸨X⸩), 0 < g →
  w782387 F K g → (∃ t, (j t).order = 1) → w060579 g (w801563 j) ∧
    (∃ C : w569116 F g, C.v225906 ∧ (C.w184541 fun _ : Unit => 1) ∧ C.ring = w801563 j) ∧
    ∀ w : FinitePlace F, w130293 K g w.1 → ∃ (O : Subring F) (C : w569116 O g) (μ : Fˣ) (Φ : F⸨X⸩ ≃ₐ[F] F⸨X⸩),
      (∀ a, a ∈ O ↔ w a ≤ 1) ∧ C.v225906 ∧ (C.w184541 fun _ : Unit => 1) ∧ w575226 μ Φ ∧
        (w801563 j).map (Φ : F⸨X⸩ →ₐ[F] F⸨X⸩) = (C.map O.subtype).ring

def w052580 : Prop := ∀ (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K] (g : ℕ) (j : K →ₐ[F] F⸨X⸩), 0 < g →
  w782387 F K g → (∃ t, (j t).order = 1) → w742906 g (w801563 j) ∧
    ∀ w : FinitePlace F, w (small g) = 1 → w130293 K g w.1 → w060234 g (w801563 j) w.1

def w418353 : Prop := ∀ (F : Type) [Field F] [NumberField F] (m : ℕ) (A : Subalgebra F F⸨X⸩) (h : ℝ),
  w630947 m A h → w831770 m A h

def w651770 : Prop := ∀ (g r : ℕ) (ε B : ℝ), 0 < g → 0 ≤ ε → ε ≤ 1 → w466439 g r ε B →
  w951758 g r ε (B + 2 * r * small g)

def w028130 : Prop := w052580 → w651770

def w737868 : Prop := v251379 → w110534

def w503582 : Prop := v251379 → w110534 → w279371

def w009499 : Prop := v174840 → v251379 → w110534 → w279371 → v286846

def w855401 : Prop := v174840 → v775441

def w753449 : Prop := v251379 → v703907 → v208295

def w672904 : Prop := v251379 → v703907 → v208295 → w446596

def w361477 : Prop := v251379 → v703907 → w446596 → v384566

def w180420 : Prop := v174840 → v251379 → w110534 → v703907 → w446596 → v384566 → v413340

def w377635 : Prop := v174840 → w110534 → v286846 → v775441 → v703907 → v208295 → v413340 → v827334

def w295305 : Prop := v174840 → v286846 → v775441 → v827334 → w170950

def w713507 : Prop := w920195 → w418353 → w028130

structure w836271 : Prop where
  closure : v251379
  regular : v703907
  w071399 : w418353
  w160900 : w737868
  w370232 : w503582
  w658876 : w009499
  w386139 : w855401
  dimension : w753449
  w069986 : w672904
  parameter : w361477
  expansion : w180420
  model : w377635
  w910270 : w295305
  w281977 : w713507

theorem w836271.top (s : w836271) (c : v174840) (p : w920195) :
    w170950 ∧ w028130 := by
  have w160900 := s.w160900 s.closure
  have w370232 := s.w370232 s.closure w160900
  have w658876 := s.w658876 c s.closure w160900 w370232
  have w386139 := s.w386139 c
  have dimension := s.dimension s.closure s.regular
  have w069986 := s.w069986 s.closure s.regular dimension
  have parameter := s.parameter s.closure s.regular w069986
  have expansion := s.expansion c s.closure w160900 s.regular w069986 parameter
  have model := s.model c w160900 w658876 w386139 s.regular dimension expansion
  have w910270 := s.w910270 c w658876 w386139 model
  have w281977 := s.w281977 p s.w071399
  exact ⟨w910270, w281977⟩

end w439130.w705092.Field
