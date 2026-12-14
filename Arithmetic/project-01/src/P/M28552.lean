import P.M58533
import P.M48934
import P.M89115
import P.M83951
import P.M45561
import P.M62886
import P.M59455
import P.M10204
import P.M01198
import P.M00543

namespace w595962

open w807688

theorem w954889 : w604223 := by
  refine fun K _ A w => ⟨fun good => ?_, fun ⟨G, p, _, _, φ⟩ => w150752 K A w ⟨G, p, φ⟩⟩
  have model {r : ℕ} (hr : r.Prime) := w977094 hr w805327 w150462 w363028
    (w043978 hr.two_le) (w983939 hr.two_le) w496358
    (w692113 hr.two_le) w596424 K A w
  obtain ⟨E⟩ : Nonempty (v200799 w) := (v790910.w153490 w).map fun E => ⟨E.p, E.e, E.above⟩
  obtain ⟨G, _, _, ⟨φ⟩⟩ := (Ne.ne_or_ne E.p (show 2 ≠ 3 by decide)).elim
    (fun h => model Nat.prime_two E h.symm good) fun h => model Nat.prime_three E h.symm good
  exact ⟨G, ‹_›, ‹_›, w121221 φ, ⟨φ⟩⟩

end w595962
