import P.M11232
import P.M75009
set_option autoImplicit false

namespace w675311.K
open Set IntermediateField w428008

theorem w469082 : w914356 → v745445 := fun o k E _ _ _ _ n r z D η f l _ h => by
  have := fg_top_iff.1 f.fg
  have : CharZero (w220534 η) := charZero_of_injective_algebraMap (algebraMap k _).injective
  have d := fun S y => ((o.w643805 (w220534 η) E).1 S y).1
  obtain ⟨y, t⟩ := v072991 η f.tb l (fun g => (h g).elim fun P u => flat η u.1 u.2) d
  obtain ⟨D', u, -⟩ := (o.w676138 (w220534 η) E (fg_top_iff.2 (.of_comp k _ E)) (Fin r) y t).1
  exact ⟨w220534 η, y, D', fun _ m => m, fg_top_iff.2 (v121055 _ f.tb), fun a m => mem_bot.2 ⟨⟨a, fun i => d ∅ a (m.tower_top _) (w685942 η i) fun _ => False.elim⟩, rfl⟩, u⟩

end w675311.K
