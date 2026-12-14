import P.M86467
import P.M74950
import P.M98665
import P.M64258
import P.M29224

namespace w439130.w705092.Cone
open w439130.V.w618655 w439130.V.w214750 w439130.v262029.w374723.w410618

theorem w030173 : (w126701^[20] fun b => ack (4 * b + 21) (b + 5)) = w126701^[10] w888625 := by
  rw [w888625, ← Function.iterate_add_apply]

theorem w289661 : w767388 (w126701^[20] fun b => ack (4 * b + 21) (b + 5)) := by
  rw [w030173]
  exact w394067.1.w812168 10

theorem w101212 : Computable (w126701^[20] fun b => ack (4 * b + 21) (b + 5)) := by
  have all : ∀ G : ℕ → ℕ, Computable G → ∀ i, Computable (w126701^[i] G) := fun G hG i => by
    induction i with
    | zero => exact hG
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      exact w109543 _ ih
  rw [w030173]
  exact all _ w394067.2.1 10

theorem w894687 : w855058 (w126701^[20] fun b => ack (4 * b + 21) (b + 5)) w992774 := by
  rw [w030173]
  exact w627043 w374723.w652370 w652370 w394067.1 (fun _ => le_rfl)
    (w394067.2.2 _ fun _ => le_rfl).all.1

end w439130.w705092.Cone
