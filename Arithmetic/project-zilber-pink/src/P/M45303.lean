import P.M71022
import P.M63827

set_option autoImplicit false
set_option exponentiation.threshold 999
namespace w399838.w814828
open w581521 w399838.Y
theorem w774379 [w028937] {n : ℕ} {P Q : w427199 n ℂ} (i : P * Q = 1) : w588642 ((w943200 n).v873474 (w943200 P)) (w943200 Q) (v836415 1) :=
  haveI := w283499 (S := (w943200 n).v873474 (w943200 P)) (T := (w943200 n).v873474 (w943200 P)) (U := w943200 Q) 9 fun R b h =>
    Matrix.inv_eq_right_inv i ▸ (v129527.w728410 R n P b h.1 h.2).2
  inferInstance
end w399838.w814828
