module

public import P.M48707
public import P.M90392
import P.M64297

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w357961.w080701
open w903466 v767560
variable {p : ℕ} [Fact p.Prime] {W : w630197 p} {j : ℕ}

variable [W.IsDense] {D : v873289 W} {η l : ℝ} {G : w583508 W j}
theorem w783147 (h : w478944 p η l) (hG : w767388 D η l j G) : Nonempty (w787681 D η l G) := by
  obtain ⟨T⟩ := w748869 W.mass (w596133 W j) (w071100 G) fun g => (w694488 h hG g).mono fun _ hd => hd.1
  obtain ⟨Z, hF, hH⟩ := (w855494.w862558 T h hG).w875087 T.mass
  exact ⟨T, Z, hF, hH⟩

end w357961.w080701
