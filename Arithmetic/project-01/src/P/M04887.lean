import P.M25714
import P.M28964
import P.M34946
import P.M82607
import P.M74797

set_option autoImplicit false
namespace w299695.J
open w810138 w647707

theorem w664351 : P.w878967 := P.M.w826244 (w990010 ⟨⟩)
theorem w523995 (g M : ℕ) (hM : 0 < M) (T : Finset (w529675 g M)) : T ∈ w102747 g M ↔ w527224.w590911 T :=
  w052368.trans (w052580.w080915 hM T)
theorem w147913 : w636366 := w080145 w016017.2.2.2.2.2.1 w645496.w394363

structure w130799 : Prop where
  top : w424917
  good : w101002
  w327868 : P.w914625
  w107538 : P.w667099
  w535738 : P.w505745
  w062138 : P.w163754
  w361913 : w008321
  w292589 : w595886
  cut : Q.w551450
  eqn : Q.w099309

theorem w577406 (o : w130799) : w374723 :=
  have c := P.w075181 w664351
  o.top o.good w263895 w927982
    (o.w062138 w664351 o.w327868 (o.w107538 w664351 c o.w327868 (P.w972016 w664351 c P.w767747 o.w327868)) (o.w535738 w664351 c o.w327868)) w230826 o.w361913
    (w645496.w638254 w850516 o.w292589) (o.eqn (w806220 ⟨⟩) o.cut) w147913 (w645496.w916709 w850516)

end w299695.J
