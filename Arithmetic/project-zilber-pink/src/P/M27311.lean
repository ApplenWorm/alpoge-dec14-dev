import P.M37361
import P.M72383

set_option autoImplicit false
namespace w228282.w642562
theorem w232386 (G : w486896) (l : w326116) (b : w920562) (wt : w930260) (h0 : v019152) (w656176 : w056784.w638137) (al : w824166 8) (w935624 : w302155 8) :
    w056784.w962428 :=
  w975682 G l b.w094850 wt h0 (fun g M lv => ⟨_, _, (w656176 g M (lv.mono (by norm_num) le_rfl)).good⟩) al w935624 (w793138 G l b w656176) (w645297 l)
end w228282.w642562
