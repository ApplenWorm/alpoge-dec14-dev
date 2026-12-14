import P.M17284
import P.M86607
import P.M78803
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [w399838.w814828.w028937]
set_option autoImplicit false
noncomputable section
namespace w581521.w380013
open Matrix w063846 MvPolynomial
variable {D : w063846} {C : D.v410370} {p : ℕ} [Fact p.Prime] (e : w579524 D C p) {M : ℕ} (N : ℕ) (a a' : w933418.w289150 e.w C e.s M)
  (κ : w427199 D.n (w119390 p)) {A : Type} [CommRing A] (j : e.W →+* A)
def w856524 : Prop := w786381 (w185926 := (w399838.Y.v836415 34)) (Sₜ := w399838.Y.w632472.top) fun e _ => w473265 e
end w581521.w380013
