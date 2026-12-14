module
public import P.M17457
public import P.M87874

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
namespace w883580.Field.w682013
open w357961

variable {T : v556251} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem w865360 (t : Matrix κ ι ℤ) {X Y : T.Sub ι} (h : Y ≤ X) :
    T.rel X Y = T.rel (X.map t) (Y.map t) +
      T.rel (X ⊓ (⊥ : T.Sub κ).v663963 t) (Y ⊓ (⊥ : T.Sub κ).v663963 t) := by
  rw [T.tow924590.w865360 t h]
  congr 1
  refine T.tow924590.v518576 ?_
  exact le_antisymm (le_inf inf_le_left (le_inf inf_le_right (inf_le_left.trans inf_le_right)))
    (le_inf inf_le_left (inf_le_right.trans inf_le_left))

theorem w101176 [DecidableEq ι] (t : Matrix κ ι ℤ) (s : Matrix ι κ ℤ) (h : s * t = 1) (X Y : T.Sub ι) :
    T.rel (X.map t) (Y.map t) = T.rel X Y :=
  T.tow924590.w101176 h X Y

end w883580.Field.w682013
