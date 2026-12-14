import P.M36625
import P.M26487
import P.M33562
import P.M73512
import P.M83926

set_option autoImplicit false
namespace w837530.w450164
open w581521 w399838 w399838.K
variable {F : ℕ → ℕ} (g : w265480 F)
include g
theorem w977766 (pd : w234091.v499387) : w019768 (w733626 F) := fun D D' R a b =>
  let ⟨E, e, h⟩ := pd D D'; ⟨E, e, h, w276988.w899648 (w261064 h a b) (o097893 (w601798 g a.1) (R + R) 99)⟩
theorem w678970 (pd : w234091.v499387) (l1 : w810138.v804937) (w285968 : w810138.w129794) (pt : w174642.w188430) (on : w174642.w242089) : w665131 (w733626 F) := fun _ D R l s => by
  obtain ⟨G, ρ, π, t, v, h⟩ := w101306 l1 w285968 pt on l s.1
  obtain ⟨E, e, p⟩ := pd G D
  have w : A 74 R + A 74 R ≤ w733626 F R := (o097893 (w975141 s.1) ((w975141 s.1).v836415 74 + (w975141 s.1).v836415 74) 75).trans (w349825 g (n := 99) (by omega) R)
  have u := w276988.w899648 s (P.w214441 74 R)
  have o := le_of_add_le_left w
  exact ⟨⟨D, G, E, ρ, π, e, t, p⟩, rfl, w276988.w899648 u o, w276988.w899648 v o, w276988.w899648 (w261064 p v u) w, fun i => w276988.w999189 (h i) o⟩
theorem w883421 (w942729 : w651187.w349564) (red : w399838.w883958 F) : w651064 (w733626 F) := fun D R s _ _ _ u v w ⟨_, a, d⟩ ⟨_, b, e⟩ =>
  let ⟨_, c, h⟩ := w942729 D R s.1 ⟨s.2.1.1, fun i j k => Int.ofNat_le.1 ((Int.natCast_natAbs _).trans_le (s.2.1.2 i j k))⟩
  w984098 g c (fun U X k => (h U X k).1) red s u v w a d b e
end w837530.w450164
