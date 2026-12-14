import P.M74127
import P.M75331

namespace w230523
open Matrix
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

theorem w292589 : w428923 := fun ι _ _ => by
  obtain ⟨c, hc⟩ := N.v044035 (n := ι)
  refine ⟨c, fun 𝔫 q δ U hp hq _ hU H x hx ht i j => ?_⟩
  have := hc 𝔫.toSubmodule U δ q x ⟨fun a ha b hb => 𝔫.lie_mem ha hb, hp, fun u hu => (hU u hu).1,
    fun u hu => (hU u hu).2, fun r hr x hx h i j => Int.natAbs_dvd.1 (H r.natAbs
      (Int.natCast_dvd_natCast.1 (Int.natAbs_dvd.2 hr)) x hx (fun u hu => Int.natAbs_dvd.2 (h u hu)) i j)⟩
    (Int.natCast_ne_zero.2 hq.ne') hx (fun w hw => trace_mul_comm x w ▸ ht w hw) i j
  exact_mod_cast this

end w230523
