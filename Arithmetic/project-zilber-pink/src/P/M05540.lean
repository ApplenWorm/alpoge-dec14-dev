module
public import P.M51880
public import P.M03944
public import P.M67163
public import P.M39593
public import P.M54801

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open scoped NumberField
namespace w883580.Field
open w357961

theorem w343842 (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (A : v746865) (deg : v622112 A)
    (w727006 : deg.w339979 2000) (exact : w230002 A) (frob : w347031 A) (input : w370318) :
    ∃ h : v166225 L, h.A = A ∧ HEq h.deg deg := by
  classical
  obtain ⟨E, hA, w795580⟩ := Ext.w605269 L A deg w727006 exact frob input
  refine ⟨{ toExt := E
            w683382 := E.w726129
            res := E.w202508
            w509221 := ?_
            w167406 := fun p => (E.w125661 p).a
            w774904 := ?_
            w956883 := ?_
            w824971 := ?_
            w981906 := fun P s hs {_ _} _ _ t S => E.w239058 P s hs t S }, hA, w795580⟩
  · intro p κ _ _ S
    exact E.w389798 p.1.ι _ _ S
  · intro p g κ _ S
    exact E.w414184 p (E.w125661 p).w963359 (E.w125661 p).ε (E.w125661 p).hε (E.w125661 p).w316566 (E.w125661 p).hε0
      (E.w125661 p).hu (E.w125661 p).hu' (E.w125661 p).hcard (E.w125661 p).a (E.w125661 p).ha g S
  · intro p g κ κ' _ _ t S hS
    exact w005550.w956883 (E.w125661 p).w963359 (E.A.w167406 p.1.P) (E.w125661 p).a (E.w125661 p).ha g t S hS
  · intro p U hU U' hU'
    exact E.w688281 p (E.w125661 p).w963359 (E.w125661 p).ε (E.w125661 p).hε (E.w125661 p).w316566 (E.w125661 p).hε0
      (E.w125661 p).hu (E.w125661 p).hu' (E.w125661 p).hcard U U' hU hU'

end w883580.Field
