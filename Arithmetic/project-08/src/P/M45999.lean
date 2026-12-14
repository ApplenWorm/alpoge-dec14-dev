module
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
public import Mathlib.RingTheory.Kaehler.Basic
public import Mathlib.RingTheory.Valuation.ValuationSubring

@[expose] public section

noncomputable section
namespace w439130.w843312
open Module

section w897473
variable (F K : Type) [Field F] [Field K] [Algebra F K]

structure w106222 : Prop where
  fg : (⊤ : IntermediateField F K).FG
  trdeg : Algebra.trdeg F K = 1
  closed : ∀ x : K, IsAlgebraic F x → x ∈ Set.range (algebraMap F K)

def w358831 (O : ValuationSubring K) : Prop := ∀ c : F, algebraMap F K c ∈ O

def w317210 (O : ValuationSubring K) (s : Ω[K⁄F]) : Prop :=
  ∃ (n : ℕ) (a u : Fin n → K), (∀ i, a i ∈ O) ∧ (∀ i, u i ∈ O) ∧ s = ∑ i, a i • KaehlerDifferential.D F K (u i)

def w523726 (s : Ω[K⁄F]) : Prop := ∀ O : ValuationSubring K, w358831 F K O → w317210 F K O s

def w236986 : ℕ := finrank F (Submodule.span F {s : Ω[K⁄F] | w523726 F K s})

def w627467 : Set (ValuationSubring K) :=
  {O | w358831 F K O ∧ ∀ x ∈ O, ∃ c : F, O.valuation (x - algebraMap F K c) < 1}

end w897473

end w439130.w843312
