import P.M56867
import P.M29224

namespace w439130.v262029.w374723.w410618
open w439130.V.w618655 w439130.V.w214750

theorem w898027 : w919071 := by
  have h₀ : Computable fun b => ack (4 * b + 21) (b + 5) := computable₂_ack.comp
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 4) Primrec.id) (Primrec.const 21)).to_comp
    (Primrec.nat_add.comp Primrec.id (Primrec.const 5)).to_comp
  have all : ∀ i, Computable (w126701^[i] fun b => ack (4 * b + 21) (b + 5)) := fun i => by
    induction i with
    | zero => exact h₀
    | succ i ih => rw [Function.iterate_succ_apply']; exact w109543 _ ih
  exact all 10

end w439130.v262029.w374723.w410618
