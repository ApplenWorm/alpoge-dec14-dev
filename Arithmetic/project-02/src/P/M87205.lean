module
public import P.M77348

@[expose] public section

noncomputable section

namespace w439130.w250134

open w563048.V w655421 IntermediateField Module

structure v760493 (k L w091031 w084172 : Type) [Field k] [Field L] [Algebra k L] [Field w091031] [Field w084172]
    [Algebra w091031 w084172] where
  W : ValuationSubring L
  w422597 : W →+* w084172
  w978319 : W.comap (algebraMap k L) →+* w091031
  w103644 : Function.Surjective w422597
  w096785 : ∀ f : W, w422597 f = 0 ↔ W.valuation (f : L) < 1
  w465100 : Function.Surjective w978319
  w078830 : ∀ a : W.comap (algebraMap k L),
    w422597 ⟨algebraMap k L a, a.2⟩ = algebraMap w091031 w084172 (w978319 a)

namespace v760493

variable {k L w091031 w084172 : Type} [Field k] [Field L] [Algebra k L] [Field w091031] [Field w084172] [Algebra w091031 w084172]
  (R : v760493 k L w091031 w084172)

abbrev w946951 : ValuationSubring k := R.W.comap (algebraMap k L)

abbrev v055553 : Valuation L R.W.ValueGroup := R.W.valuation

open Classical in
def v711957 (f : L) : w084172 := if h : f ∈ R.W then R.w422597 ⟨f, h⟩ else 0

open Classical in
def w593247 (a : k) : w091031 := if h : a ∈ R.w946951 then R.w978319 ⟨a, h⟩ else 0

def w389292 (E : Submodule k L) : Submodule w091031 w084172 := Submodule.span w091031 (R.v711957 '' (E : Set L))

structure w595652 (x : L) : Prop where
  mem : x ∈ R.W
  transcendental : Transcendental w091031 (R.v711957 x)
  finrank_eq : finrank w091031⟮R.v711957 x⟯ w084172 = finrank k⟮x⟯ L

structure v407544 : Prop where
  w500693 : ∃ x, R.w595652 x
  w858492 : w236986 k L = w236986 w091031 w084172

structure w920838 (K : Type) [Field K] [Algebra K L] : Prop where
  w500693 : ∃ x : K, R.w595652 (algebraMap K L x)
  w858492 : w236986 k L = w236986 w091031 w084172
  w477668 : adjoin w091031 (Set.range fun f : K => R.v711957 (algebraMap K L f)) = ⊤

def v367619 {F : Type} [Field F] [NumberField F] [Algebra F L]
    (l : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers F)) : Prop :=
  ∀ a : F, algebraMap F L a ∈ R.W ↔ l.valuation F a ≤ 1

structure w808210 {ι : Type} (u : ι → L) : Prop where
  mem : ∀ i, u i ∈ R.W
  linearIndependent : LinearIndependent w091031 fun i => R.v711957 (u i)

structure w012146 {ι : Type} (x : L) (y : ι → L) : Prop where
  w712338 : R.w595652 x
  mem : ∀ j, y j ∈ R.W
  linearIndependent : LinearIndependent w091031⟮R.v711957 x⟯ fun j => R.v711957 (y j)
  span_eq_top : Submodule.span w091031⟮R.v711957 x⟯ (Set.range fun j => R.v711957 (y j)) = ⊤

structure v967289 (z : L) : Prop where
  mem : z ∈ R.W
  isSeparating : w903725 k z
  w584032 : w903725 w091031 (R.v711957 z)
  w024263 : ∀ f ∈ R.W, w093574 k z f ∈ R.W
  w935466 : ∀ f ∈ R.W, R.v711957 (w093574 k z f) = w093574 w091031 (R.v711957 z) (R.v711957 f)

def w300617 (sp : v921748 k L → v921748 w091031 w084172) : Prop :=
  ∀ D : w385141 k L, ∀ f ∈ w169090 D, R.v711957 f ∈ w169090 (D.mapDomain sp)

end v760493

def w127933 {F : Type} [Field F] [NumberField F] (K k L : Type) [Field K] [Field k] [Field L] [Algebra F L]
    [Algebra K L] [Algebra k L] (l : IsDedekindDomain.HeightOneSpectrum (NumberField.RingOfIntegers F)) : Prop :=
  ∃ (w091031 w084172 : Type) (_ : Field w091031) (_ : Field w084172) (_ : Algebra w091031 w084172) (_ : IsAlgClosed w091031) (_ : w523590 w091031 w084172)
    (R : v760493 k L w091031 w084172), R.v367619 l ∧ R.w920838 K

end w439130.w250134
