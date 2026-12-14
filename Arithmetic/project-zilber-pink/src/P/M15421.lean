import P.M58596

set_option autoImplicit false
namespace w943192
open w581521

def w606609 : Prop := ∀ S, w927362 S
def w486896 : Prop := (∃ S, v116446 S ∧ w527224 S) → w789668
theorem w349878 (h : w234091.w270490) (a : w883958) (b : w112019) (c : F.w249175) (d : F.w997614) (e : w234091.v132643) (f : w234091.w453409) (t1 : w234091.v999912) (t2 : w234091.w074002)
    (w823203 : w234091.w561525) (w748634 : w234091.w276988) (w874698 : w234091.v206540) (w673434 : w234091.w811975) : w606609 := h a b c d e f t1 t2 w823203 w748634 w874698 w673434
theorem v480369 (t : w810138.F.w099475) (spec : w701412) (w059429 : w943397) (st : v542856) (lt : w606609) (w040329 : w213610) : w486896 := fun h =>
  top (fun S => v116446 S ∧ w527224 S) t h spec w059429 st (fun _ w => w.1) (fun _ w _ => w.2) lt w040329
structure w188106 : Prop where
  given : w486896
  conj : w581521.w573373
  fn : w581521.w365847
  w199536 : w581521.w183055
  w401430 : w581521.w700457
  w373194 : w581521.w234091.w001289
  leaf : w581521.w234091.w356848

end w943192
