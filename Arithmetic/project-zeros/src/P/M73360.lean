module

public import P.M22798

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace w920300.v476373.w083122
open w357961 w357961.w080701 w903466 w883580 w883580.Field w883580.Field.v690086

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w892282 (w : w178017 L) {q q' : ℕ} [NeZero q] [NeZero q'] {κ : Type} [Fintype κ] [DecidableEq κ]
    (X : w131897 → w778835 w.D q') (w975236 : κ → w131897 → w778835 w.D q) (hU : w369767 (v908891 X fun o k => w975236 k o)) :
    w369767 (v908891 X fun o k => w.w425505 1 (w975236 k) (fun o' => -w.w623945 1 X o') o) := by
  classical
  let s : w778835 w.D q' → w778835 w.D q := fun x => w909024 (w.v072991 1) q (-w136914 (w.v072991 1) x)
  let e : w778835 w.D q' × (κ → w778835 w.D q) ≃ w778835 w.D q' × (κ → w778835 w.D q) :=
    { toFun := fun p => (p.1, fun k => p.2 k + s p.1)
      invFun := fun p => (p.1, fun k => p.2 k - s p.1)
      left_inv := fun p => Prod.ext rfl (funext fun k => add_sub_cancel_right (p.2 k) (s p.1))
      right_inv := fun p => Prod.ext rfl (funext fun k => sub_add_cancel (p.2 k) (s p.1)) }
  exact w063112.w523873 hU e

end w920300.v476373.w083122
