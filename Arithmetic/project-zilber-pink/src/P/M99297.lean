import P.M56266
import P.M18682
import P.M54977

set_option autoImplicit false
namespace w228282.w139439
open w810138 w228282.w642562 w056784

theorem w200921 (w367541 : w468798.w153466) (w266215 : w468798.w490032) (w030712 : w468798.w710860) (c0 : w468798.v458626) (ci : w468798.w218678) (c2 : w468798.w817818) (p1 : w250134.w047994)
    (w541791 : w250134.w745613) (h3 : w250134.w478572) (re : w527224.w731722) (w228561 : w527224.w682842) (op : w527224.w971083) (w969539 : w645496.w172155) (w120277 : w299695.w329725)
    (f2 : w230523.w367924) (c1 : w230523.v739701) (X : B.v479324) (w021248 : w363719) (w656176 : w638137) (hq : ∀ g M, 0 < M → ∀ U, U ∈ w102747 g M ↔ w527224.w590911 U)
    (w535350 : w344132) (lc : w056784.L.w727173) :
    ∀ g M, v080436 8 g M → ∀ r R, w863139 g r M R → w293906 g r M (w299695.E 42 R) := fun g M lv r R w785716 => by
  have w568345 : v080436 6 g M := ⟨lv.1, (Nat.factorial_dvd_factorial (w299695.w848451 (by norm_num) _)).trans lv.2⟩
  have hR : w299695.w524132 R := (w656176 g M w568345).pure.1.1.w641148.mono w785716.1
  refine w561538 w367541 w266215 w030712 c0 ci c2 p1 w541791 h3 re w228561 op w969539 w120277 f2 c1 X w021248 (w656176 g M w568345) (hq g M lv.1) w535350 w568345 w785716 ?_
  rw [← w299695.w579519 40 1]
  exact lc _ M lv.v863677 _ _ ⟨w299695.w718892 1 w785716.1, (add_add_add_comm g g r r).trans_le (w056784.R.w502888 hR w785716.2 w785716.2)⟩
end w228282.w139439
