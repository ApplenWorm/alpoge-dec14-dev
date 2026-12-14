module

public import P.M44948
public import P.M27881
public import P.M65867
public import P.M21443
public import P.M22305

@[expose] public section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace w920300.w296662.w565755.v084879
open w357961 w357961.w075803 w903466 w357961.w560388 w920300.w296662
open w357961.w080701 (w702044 w617383 w234091 v663444)

variable {p : ℕ} [Fact p.Prime] {m : ℕ} {Ω : w322504.{0} (w702044 p)} {κ : ℝ} {X : w248723 m Ω κ}

def w684909 (O : w585063 X) (v : w844553 p) (j : ℕ) (y : Ω.F) : Prop :=
  X.Over {N | w858603 1 0 N} y ∧
    (y ⊞₂ X.ζ (v642264 (v663444 0) (m + 1 - j))) ⊞₂ X.ζ (v657442 (v663444 0)) = O.pt ((p : v608917 p) ^ (m + 1 - j) • v) ⊞₂ X.ζ (v657442 (v663444 0))

def w151472 (g : w234091 p m) (i : ℕ) : Prop := ∀ l, g.1 (v663444 l) = v663444 (Equiv.swap 0 i l)

end w920300.w296662.w565755.v084879
