import P.M18246
import P.M69372
import P.M02019
set_option autoImplicit false
namespace w399838.w814828
open w581521 w399838.w693945

theorem w872332 (aut : w810138.F.w781405) (cn : w964983.w731612) (sl : w234091.SL) (w774495 : w632733.w363655) (fn : w365847) (cr : w438664.w224932) (w962180 : w438664.w195365) : w134636 := fun S D R a b i => by
  obtain ⟨-, -, ⟨c, l, h⟩, n⟩ := i.w190975 (cr D a b)
  have B := i.abs.1
  exact ⟨2 * (R * R) + 2 + c, up (ad B (j := 3) (ad B (v665522 B (w220534 B (by omega)) (v665522 B (j := 0) le_rfl le_rfl)) (w220534 B (by omega))) (v381367 l)),
    fun p _ v j q => w438664.w579530.w921836 aut cn sl w774495 fn w962180 h i.w882505 n p v j (by omega)⟩

end w399838.w814828
