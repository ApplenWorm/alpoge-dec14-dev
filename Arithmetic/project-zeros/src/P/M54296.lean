module

public import P.M58629

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v307400.w153456

open w883580 w357961 w357961.w080701 w903466 w920300.w502244 w920300.v307400

variable {w : w883580.w178017} {Pl w776805 σ : Type} [Fintype σ] [DecidableEq σ] (e : w561867 Pl w776805 σ)

def w884070 {Q : σ → ℕ} [∀ α, NeZero (Q α)] (J : ∀ α, w889322 w (ZMod (Q α))) (u : ℤ) (N : σ → ℕ)
    [∀ α, NeZero (N α)] : w889322 w (Box Q × Box N) :=
  v477383.w062687 1 Prod.fst (v477383.v663963 (fun V : Box Q × Box N => w961946 V.1 V.2) w876560 (w479061 e J u))

end w920300.v307400.w153456
