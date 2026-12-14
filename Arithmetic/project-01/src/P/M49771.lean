import P.M17918
import P.M66428
set_option autoImplicit false

namespace w675311.C
open MvPolynomial w341306 w675311.B

theorem w575681 : w725441 → w965656.v338195 := by
  intro o N n d a b K _ _ S I a0 w277002 M g
  refine ⟨((o.w727006 N n K I).1 d a b M).1, M.cut, fun R _ _ x f => ?_, fun v m => (g v m).imp fun _ q => ((o.w727006 N n _ _).1 d a b q).1⟩
  obtain ⟨J, _, G, h, rfl⟩ := w399778.w228561 M.cut
  obtain ⟨⟨l, w110838⟩, R₀, _, _, x₀, w439045, gt⟩ := w399778.v749107 o.tov119115 o.w515127 o.w716370 a0 w277002 h M
  have w583643 : w029298 G x := ⟨⟨fun z => w110838 ((f.1 _ 1 (isHomogeneous_X K l)).2 ((aeval_X x l).trans (congrFun z l))), f.1⟩, f.2⟩
  obtain ⟨e⟩ := (o.w689634 N d K R₀ J G x₀ h w439045).2.2.1 R x w583643
  exact w399778.v159054 o.sub e gt (o.w689634 N d K R J G x h w583643).2.1
end w675311.C
