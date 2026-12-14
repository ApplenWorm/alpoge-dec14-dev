module
public import P.M63913
public import P.M42288

@[expose] public section

namespace w387988

open UpperHalfPlane

theorem w935574 :
    w387988.w556623 = UpperHalfPlane.w556623 :=
  rfl

theorem w359319 :
    w387988.w409926 = UpperHalfPlane.w409926 :=
  rfl

theorem w270375 :
    w387988.w494153 = UpperHalfPlane.w494153 :=
  rfl

theorem w545620 : w158472 := by
  intro G _ _ red F k T M hF hbdd hk hT hM hequiv w725415
  rw [w935574, w359319,
    w270375] at *
  exact w906930 red F hF hbdd hk hT hM hequiv w725415

end w387988
