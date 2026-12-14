module
public import Mathlib.Computability.TuringMachine.Computable
public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.List.Sort
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Q.M17382
public import Q.M58372
public import Q.M64183
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Q.M82482

@[expose] public section
set_option linter.unusedSectionVars false
namespace w983227
class Val where
  K : Type
  [w674330 : Field K]
  [w399631 : Fintype K]
attribute [instance] Val.w674330 Val.w399631
open Finset w552359 Classical
open W (F)
open Comp (w843220 w733006 w410035 w513146)
variable [Val]

variable {ι κ : Type} {s s' : ℕ} {Φ Ψ : (ι → F) → 𝕂}

end w983227
