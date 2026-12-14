import Mathlib

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w018216

open Polynomial

variable {L : Type} [Field L]

noncomputable def w166291 (G : L[X][X]) : ℕ := (Polynomial.Bivariate.swap G).natDegree

noncomputable def w901615 (G : L[X][X]) : ℕ := G.natDegree

def box (p q : ℕ) : Set L[X][X] := {G | w166291 G ≤ p ∧ w901615 G ≤ q}

def w195482 (G : L[X][X]) : Set (L × L) := {z | Polynomial.evalEval z.1 z.2 G = 0}

def w030724 (m : ℕ) (w131897 : L[X][X]) : Prop :=
  Irreducible w131897 ∧ 1 ≤ w166291 w131897 ∧ w166291 w131897 ≤ m ∧ 1 ≤ w901615 w131897 ∧ w901615 w131897 ≤ m

end w018216
