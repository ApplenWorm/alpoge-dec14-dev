import P.M25323
import P.M57991
set_option autoImplicit false

namespace w740347.w821864
theorem w555825 (k : Type) [Field k] [CharZero k] : v579169 k := fun _ _ _ _ _ _ O _ z _ _ f d =>
  have := f.fin
  (w196953.J.w448361 (w196953.v401834 k) O.valuation f.dual f.ind (fun c => (O.valuation_le_one_iff _).2 (d.1 c)) d.2.1 d.2.2 z).imp_right
    fun h m => h fun j => (O.valuation_le_one_iff _).2 (m j)
end w740347.w821864
