module
public import P.M58629
public import P.M85243

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v307400.w761928.w297494

open w883580 w357961 w357961.w080701 w903466 w920300.w502244 w920300.v307400

variable {Pl w776805 σ : Type} (e : w561867 Pl w776805 σ) {N Q : σ → ℕ}

def w861512 (u : ℤ) (z : Box N) (π : Pl) : Bool :=
  decide (((z (e.up π)).val : ℤ) + u * ((z (e.lo π)).val : ℤ) < 0 ∨
    (N (e.up π) : ℤ) ≤ ((z (e.up π)).val : ℤ) + u * ((z (e.lo π)).val : ℤ))

def w810592 (b : Box Q) (z : Box N) (π : Pl) : Bool :=
  decide (Q (e.lo π) ≤ (b (e.lo π)).val + (z (e.lo π)).val)

def w175179 (u : ℤ) (b : Box Q) (z : Box N) : Box Q :=
  fun α => e.w381272 u (w961946 b z) α - (((e.w381272 u z α).val : ℕ) : ZMod (Q α))

end w920300.v307400.w761928.w297494
