module
public import P.M45999
public import Mathlib.RingTheory.Trace.Basic
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

@[expose] public section

noncomputable section
namespace w439130.w843312
open Polynomial IntermediateField

section Reduced
variable (k K : Type) [Field k] [Field K] [Algebra k K]

def w848205 (t : K) : Set K := {x | ∀ O : ValuationSubring K, w358831 k K O → t ∈ O → x ∈ O}

def w780280 (t : K) : Set K := {x | ∀ O : ValuationSubring K, w358831 k K O → t ∉ O → x ∈ O}

open Classical in
def w189505 (t u : K) : K :=
  if h : ∃ s : K, KaehlerDifferential.D k K u = s • KaehlerDifferential.D k K t then h.choose else 0

structure w707386 {ι : Type} [Fintype ι] (t : K) (ω : ι → K) (d : ι → ℤ) : Prop where
  indep : LinearIndependent k⟮t⟯ ω
  span : Submodule.span k⟮t⟯ (Set.range ω) = ⊤
  fin : ∀ x : K, x ∈ w848205 k K t ↔ ∃ p : ι → k[X], x = ∑ l, aeval t (p l) * ω l
  inf : ∀ x : K, x ∈ w780280 k K t ↔ ∃ a b : ι → k[X], (∀ l, b l ≠ 0) ∧ (∀ l, (a l).natDegree ≤ (b l).natDegree) ∧
    x = ∑ l, aeval t (a l) / aeval t (b l) * (ω l * t ^ (-d l))

structure w678223 {ι : Type} [Fintype ι] (t : K) (ω : ι → K) (d : ι → ℤ) (l₀ : ι) : Prop
    extends w707386 k K t ω d where
  one : ω l₀ = 1
  zero : d l₀ = 0
  pos : ∀ l, l ≠ l₀ → 0 < d l
  trace_zero : ∀ l, l ≠ l₀ → Algebra.trace k⟮t⟯ K (ω l) = 0

end Reduced

end w439130.w843312
