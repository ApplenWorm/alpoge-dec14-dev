module

public import P.M00083
public import P.M05285
import P.M09689

namespace w357961.w534253.w357961.w080701
export _root_.w357961.w080701 (w748869)
end w357961.w534253.w357961.w080701
namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w534253.w357961.w080701
open _root_.w357961 _root_.w357961.w080701
open w903466 v767560
variable {p : ℕ} [Fact p.Prime] {W : w630197 p} {j : ℕ}

variable [W.IsDense] {D : v873289 W} {η l : ℝ} {G : w583508 W j}
theorem w783147 (h : w478944 p η l) (hG : w767388 D η l j G) : Nonempty (w787681 D η l G) := by
  obtain ⟨T⟩ := w748869 (D.B w509575).w948958 _ _ fun g => (w694488 h hG g).mono fun _ => And.left
  obtain ⟨Z, hF, hH⟩ := (w855494.w862558 T h hG).w875087 T.mass
  exact ⟨⟨T, Z, hF, hH⟩⟩
end w357961.w534253.w357961.w080701
