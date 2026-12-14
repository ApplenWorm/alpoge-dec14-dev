import P.M89527
import P.M86607
import P.M18965
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [w399838.w814828.w028937]
set_option autoImplicit false
noncomputable section
namespace w581521.w851932
open Matrix Finset w063846 w581521.L Complex
open w933418 (Frame w289150 Over w940399 v159054 v083616)
open w380013 (w579524 w394300 w568236 w664428 w102026 v974137 w925180 w231902 w373940)
variable {D : w063846} {y : w295602 D.n ℝ}
section
variable {s : w933418.v088177} {E : Matrix (Fin s.N) (Fin D.n) ℂ}
variable (F : Frame s y E)
include F
variable (hy : y ∈ D.X)
include hy
end
variable {C : D.v410370} {p : ℕ} [Fact p.Prime] (e : w579524 D C p) {R : Type} [CommRing R]
theorem w426412 (w895915 : w380013.w557007) (w644784 : w380013.w460388) : w578774 := fun _ _ _ _ => ⟨1, one_pos, fun _ _ e _ _ _ a _ => w227771 e w895915 w644784 a⟩
end w581521.w851932
