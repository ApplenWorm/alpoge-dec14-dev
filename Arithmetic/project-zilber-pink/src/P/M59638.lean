module
public import P.M33057

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open scoped NNReal
namespace w883580.Field.v690086
open w357961 w903466 w357961.w080701 w883580.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

def w950391 (h : v166225 L) (u : h.W.M.F) : Prop := ∃ x : w142571 v642603, x.v818032 ∧ h.W.F x = u

def w595660 (h : v166225 L) : Prop :=
  ∀ (p : v921748 L) (x x' : w142571 v642603), x.v818032 → x'.v818032 →
    dist ((h.v485645 p).v885041 (h.W.F x)) ((h.v485645 p).v885041 (h.W.F x')) = dist (h.W.F x).w219048 (h.W.F x').w219048

theorem w448696 (h : v166225 L) : w595660 h := fun p _ _ hx hx' =>
  h.w153343 p hx hx'

end w883580.Field.v690086
