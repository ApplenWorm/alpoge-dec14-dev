module

public import P.M36796
import P.M06140

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
open w903466 v767560
set_option warn.classDefReducibility false
universe u

namespace w915910
variable {m : w915910 v642603} {J : w473935 v642603} {Δ : ℕ → w473935 v642603} (w513829 : m.v892800 J)
  (h : w887255 w142571.v818032 J Δ)
  {M : w322504.{0} ℚ} {F : w142571 v642603 → M.F} (r : v208099 w142571.v818032 J M F)
include w513829 h r
theorem v892800.v227210 : w313321 w142571.v818032 F :=
  w513829.w903551 h r
end w915910

end w357961
