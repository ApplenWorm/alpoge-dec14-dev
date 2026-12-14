import P.M32625
import P.M34855

set_option autoImplicit false
namespace w943192
open w581521

def w246112 : Prop := ∀ S, v116446 S → w527224 S
def v999912 : Prop := ∀ _ : ∀ S, v116446 S, w789668
theorem w630299 (ht : H.w196864) (sz : ∀ S, H.w621237 S) (w570589 : H.w209561) (w924829 : F.w311857) (w444202 : w810138.w527224.w248785) (cls : H.w447711) (s1 : H.w236753 true)
    (s2 : H.w236753 false) (w133764 : H.w199233) (w391106 : w573373) (w482155 : w700457) (w942729 : ∀ S, H.w084010 S) : w246112 :=
  w399875.w404545 ht sz w570589 w924829 w444202 cls s1 s2 w133764 w391106 w482155 w942729
theorem v379739 (g : w486896) (s : w777587) (h : w246112) : v999912 := fun e => s.elim fun S => g ⟨S, e S, h S (e S)⟩

end w943192
