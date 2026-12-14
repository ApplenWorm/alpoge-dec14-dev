import P.M54538

namespace w439130.v262029.w374723.w410618
open w439130.V.w214750

theorem w270140 : w161617 := by
  unfold w161617
  have h : w958404 = fun g => ack 13 (g + 5) := rfl
  rw [h]
  exact computable₂_ack.comp (Computable.const 13)
    (Primrec.nat_add.comp Primrec.id (Primrec.const 5)).to_comp

end w439130.v262029.w374723.w410618
