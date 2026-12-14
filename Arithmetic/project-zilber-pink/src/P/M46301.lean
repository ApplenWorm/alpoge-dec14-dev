import P.M88968
import P.M33562

set_option autoImplicit false
namespace w837530.w740639
open w581521 w175273
theorem w489252 (pd : w234091.v499387) (F : ℕ → ℕ) (g : w399838.w265480 F) : w019768 F := fun D D' R a b =>
  let ⟨E, e, h⟩ := pd D D'; ⟨E, e, h, w532089 (w837530.w450164.w261064 h a b) (w399838.K.o097893 (w399838.K.w601798 g a.1) (R + R) 1)⟩
theorem w335339 (a : w481439) (x : w037870) (y : w281848) (l1 : w436873) (w113447 : w228282.w928204 8) (al : w740358.w809032 8)
    (fa : ∀ S, v116446 S → ∀ g M, w056784.v080436 8 g M → ∀ i : w529675 g M, Nonempty (w417289 S i)) : w105489 :=
  w769227 a x y l1 w113447 al fa (w489252 y.pd)
end w837530.w740639
