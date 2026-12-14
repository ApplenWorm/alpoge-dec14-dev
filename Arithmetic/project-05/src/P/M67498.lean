import P.M57928
import P.M31781

namespace w439130.w056610

open v861911.w749546

theorem w037171 : Computable w723117 :=
  (computable₂_ack.comp (Computable.const 12)
    (w598181 Computable.id (Computable.const 5))).of_eq fun _ => rfl

theorem w964739 : Computable₂ fun g d : ℕ => w723117 (g + d) :=
  (w037171.comp
    (Primrec.nat_add.to_comp : Computable₂ fun a b : ℕ => a + b)).of_eq fun _ => rfl

theorem w433487 : Computable w654156 :=
  (w914910 Computable.id (w148441 w037171)).of_eq fun _ => rfl

theorem w498015 : Computable₂ w847808 :=
  (w914910 Computable.fst
    ((w713201 w037171 w964739).comp
      Computable.fst Computable.snd)).of_eq fun _ => rfl

end w439130.w056610
