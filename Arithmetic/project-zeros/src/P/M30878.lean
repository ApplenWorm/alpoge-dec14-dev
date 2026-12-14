module

public import P.M48901
import P.M45690

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w080701
open w903466 v767560

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime]
open v287062
theorem w960669.w893617 (O : v011500 K (w921064 p)) (Q : w960669 O.a) (hQ : Q.w518530) :
    ∃ (O' : v011500 K (w921064 p)) (d : w202324 O.a O'.a) (P : v287062 O'.a),
      (∀ v ≠ 0, P.F v = d.w392085 (Q.F v)) ∧
      ∀ G : v287062 O.a, Q.w743117 G → ∃ G' : v287062 O'.a, d.w891620 G G' ∧ v874542 G' P :=
  Top.w893617 O Q hQ
end w357961.w080701
