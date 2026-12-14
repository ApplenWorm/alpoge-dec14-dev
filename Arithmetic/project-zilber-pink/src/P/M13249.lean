module
public import P.M66326
public import P.M71675
public import P.M83457
public import P.M04788
public import P.M37116
public import P.M49954
public import P.M52691
public import P.M24888
public import P.M03564
public import P.M96684
public import P.M00907
public import P.M25603
public import P.M62381
public import P.M98999
public import P.M58923
public import P.M48539

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
namespace w883580.Field.v690086

theorem w528948 (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (hw : w135404 L) :
    ∀ δ : ℝ, 0 < δ → δ < 1 / 2 → w536640 (w761053 L) (w844987 L) δ := by
  have w829054 : w127755 L := w420295 (w331626 (L := L))
  have w643445 : w222413 L := w661193 w829054
  have w644620 : w416668 L := w694777 (w020674 L w643445)
  have w838066 : w796216 L := w099663 w643445 (w107639 L w829054) w829054
  intro δ w522544 hδ
  exact w525077 (L := L) hw w644620 w838066 (w617316 (L := L) w644620) (w147195 (L := L) w644620)
    (w993584.w418585 (L := L) w644620) δ w522544 hδ

theorem w442776 (h : w568843) : w697485 :=
  w085564 fun L _ _ _ δ w522544 hδ =>
    w979540 (w001988 L) w522544 hδ.le
      (w528948 L (w991270 h L) δ w522544 hδ)

end w883580.Field.v690086
