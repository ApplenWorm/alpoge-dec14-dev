module
public import P.M15952
import P.M79704
import P.M15586

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section
open MeasureTheory
open scoped NNReal
noncomputable section
namespace w357961.w534253.w357961.w560388
open _root_.w357961
open w903466 w080701
variable {p : ℕ} [Fact p.Prime] {W : w630197 p} {D : v873289 W} {η l η' l' : ℝ} [W.IsDense]

theorem v707039 (h : w080701.w478944 p η l) (h' : w080701.w478944 p η' l') (sub : w247121 η' l' ⊆ w247121 η l)
    (L : w057328 D η l) (L' : w057328 D η' l') (j : ℕ) : Le (L'.G j) (L.G j) := by
  induction j with
  | zero => rw [L.zero, L'.zero]; exact fun _ _ _ => rfl
  | succ j ih =>
    exact v362312.w817567 h h' (L.good j) (L'.good j) ih sub (L.good _) (L.step j) (L'.step j)
end w357961.w534253.w357961.w560388
