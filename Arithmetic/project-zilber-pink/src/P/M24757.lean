module
public import P.M28274
public import P.M11483
public import P.M47972

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open scoped BigOperators NNReal
namespace w883580.Field.v690086.w761649
open w357961 w357961.w080701 w903466 w883580.Field

theorem w264627 {κ : Type} [Fintype κ] [DecidableEq κ] {Θ : κ → Type} [∀ α, Fintype (Θ α)]
    {V : ∀ α, w131897 → Θ α} (hV : w369767 fun o α => V α o) (a : κ) : w369767 (V a) :=
  (w834876.mp hV).1 a

theorem w400244 {Γ₁ : Type} {W₁ : w131897 → Γ₁} {κ : Type} [Fintype κ] [DecidableEq κ] {Θ : κ → Type}
    [∀ α, Fintype (Θ α)] {V : ∀ α, w131897 → Θ α} (hV : w369767 fun o α => V α o)
    (hVW : Indep (fun o α => V α o) W₁) (a : κ) :
    Indep (V a) (v908891 W₁ fun o (β : {β : κ // β ≠ a}) => V β.1 o) := by
  have hsplit : w369767 (v908891 (V a) fun o (β : {β : κ // β ≠ a}) => V β.1 o) :=
    w063112.w523873 hV (Equiv.piSplitAt a Θ)
  have h' : Indep (V a) fun o (β : {β : κ // β ≠ a}) => V β.1 o := (w250976.mp hsplit).2.2
  have h : Indep W₁ (v908891 (V a) fun o (β : {β : κ // β ≠ a}) => V β.1 o) :=
    (hVW.mono (fun ω ω' hω => Prod.ext (congrFun hω a) (funext fun β => congrFun hω β.1))
      (w063112.w656511 W₁)).symm
  exact (h.v084743 h').2

end w883580.Field.v690086.w761649
