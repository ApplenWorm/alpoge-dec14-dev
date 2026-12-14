module
public import P.M06334

@[expose] public section

noncomputable section
namespace w439130.w843312
open Polynomial

section Local
variable (k K : Type) [Field k] [Field K] [Algebra k K]

def v022011 (O : ValuationSubring K) (π : K) : Prop :=
  π ∈ O ∧ π ≠ 0 ∧ ∀ x ∈ O, O.valuation x < 1 ↔ ∃ y ∈ O, x = π * y

def v607959 (t : K) (P : k[X]) (O : ValuationSubring K) : Prop :=
  w358831 k K O ∧ t ∈ O ∧ O.valuation (aeval t P) < 1

def w716075 (O : ValuationSubring K) (w : Ω[K⁄k]) : Prop :=
  w ∈ Submodule.span k {r | ∃ c ∈ O, ∃ u ∈ O, r = c • KaehlerDifferential.D k K u}

def w884485 (t : K) (P : k[X]) : Set K := {x | ∀ O : ValuationSubring K, v607959 k K t P O → x ∈ O}

end Local

end w439130.w843312
