import P.M46731
import P.M91498
import P.M54543
import P.M38138

open scoped NNReal BigOperators
noncomputable section
namespace w439130.E.w816080
open w357961 w357961.w075803 w903466 w439130.E.v208099 w439130.E.v307400

def v987712 {σ τ : Type} (φ : (σ → ℤ) → τ → ℤ) (Z : σ → v936915) : τ → v936915 :=
  fun β ω => φ (fun α => Z α ω) β
def w628006 {B σ : Type} [Fintype B] [DecidableEq σ] (top bot : B → σ) (c : B → ℤ) (v : σ → ℤ) :
    σ → ℤ :=
  fun α => v α + ∑ β, if top β = α then c β * v (bot β) else 0
def v405171 {B σ : Type} (top bot : B → σ) : Prop := Function.Injective top ∧ ∀ β β', top β ≠ bot β'

end w439130.E.w816080
