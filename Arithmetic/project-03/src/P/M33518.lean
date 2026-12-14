module
public import P.M96204
public import P.M11897
public import P.M80757
public import P.M81072
public import P.M69958
public import P.M22919
public import P.M80699
public import P.M19222
public import P.M98182
public import P.M04998
public import P.M43589
public import P.M04263
public import P.M38018
public import P.M77052
public import P.M85222
public import P.M45336
public import P.M07901
public import P.M76564
public import P.M55540
public import P.M97236
public import P.M74136
public import P.M81074
public import P.M51039
public import P.M34714

@[expose] public section

namespace w439130.w250134.v370472

open Polynomial

theorem w978665 : w931175 := w561034

theorem w194710 : w108579 := w656438 w978665

theorem w025887 : w873788 := w546978 w978665

theorem w993319 : w212358 := w883216 w194710 w025887

theorem w402521 : w800281 := w759895 w025887

theorem w557645 : w428419 := w310606

theorem w750762 : w536087 := w115204

theorem w463114 : w527492 := w709406 w557645

theorem w521721 : w648503 := w915807 w750762 w463114

theorem w619220 : w240255 :=
  w928745 w557645 w750762 w463114

theorem w906705 : w091023 := w072046

theorem w008185 : w008075 := w787281 w463114

theorem w547107 : w017622 := w489914

theorem w062503 : w191908 := w268127

theorem w081968 : w080175 := w786154

theorem w515730 : w296475 := w541994

theorem w524274 : w364431 := w406472

theorem w876042 : w240471 := w411637

theorem w949698 : w668125 := by
  intro ι _ _ L _ v a ha hna i
  refine w062503 ι L v a 1 1 ha le_rfl ((w547107 ι L v a ha).2 hna) (fun x y h => ?_) i
  rw [one_mul] at h ⊢
  exact (hna x y).trans (max_le le_rfl h)

theorem w004165 : w631594 := by
  intro ι _ _ L _ v a ha i
  refine w062503 ι L v a (Fintype.card ι) (Fintype.card ι + 1) ha (by linarith)
    (w547107 ι L v a ha).1 (fun x y h => ?_) i
  calc v (x + y) ≤ v x + v y := v.add_le x y
    _ ≤ (Fintype.card ι + 1) * v x := by linarith

theorem w071690 : w986423 := w928177

theorem w663950 : w447688 := w904001

theorem w496564 : w605656 := w100770 w663950

theorem w931610 : w422434 := w097086 w496564

theorem w619709 : w759129 := w503925

theorem w636829 : w939154 :=
  w969654 w194710 w025887 w993319 w557645 w750762
    w463114 w521721 w619220 w008185 w931610
    w619709 w081968

def w237025.v185148 {k A : Type} [CommRing k] [CommRing A] [Algebra k A]
    (F : w237025 k A) : w237025 k A[X] where
  level := w331577 F
  mono := (w750762 k A F).1
  one_mem := (w750762 k A F).2.1
  mul_mem {m n a b} ha hb := (w750762 k A F).2.2 m n a b ha hb

end w439130.w250134.v370472
