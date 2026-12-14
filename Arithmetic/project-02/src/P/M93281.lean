import P.M38071
import P.M59996
import P.M62453
import P.M74468
import P.M15044

namespace w439130.w705092.w374723
open v746865 w439130.V.w618655

theorem w008134 (p : w836271) (s : w175802) (w382262 : w079098) : w086644 := by
  have c := w897473.w652370
  have h := (w850483 p s w477828 c.w416809 (c.w748303 w395032 w477828
    (w606633 w395032 w477828) c.w416809 (c.w563847 w395032)
    (c.w305429 w395032) c.w109836) w382262 (G := w534333.w704379)
    (v262029.w374723.w410618.w394067.1.w812168 3) fun _ => le_rfl).1 w534333.v940478.2.2.1
  have eq : w815443 = w126701^[11] w534333.w704379 := by
    rw [w815443, w534333.w704379, V.w214750.w888625, ← Function.iterate_add_apply,
      ← Function.iterate_add_apply]
  have all : ∀ G : ℕ → ℕ, Computable G → ∀ i, Computable (w126701^[i] G) := fun G hG i => by
    induction i with
    | zero => exact hG
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      exact w117275.w519636.w617252 _ ih
  rw [w086644, eq]
  exact ⟨all _ w534333.v940478.2.1 11, h _ fun _ => le_rfl⟩

end w439130.w705092.w374723
