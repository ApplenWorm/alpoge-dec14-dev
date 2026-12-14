import P.M80970
import P.M81492

noncomputable section
namespace w439130.A
open w357961.w560388.w846893 MvPolynomial w439130.v896959
open w357961.w560388 (sig)
open w357961.w560388.w574028 (ex w179394)

namespace w696014

variable {p : ℕ} [Fact p.Prime] {K : Type} [Field K]

variable {r m : ℕ}

variable (p K r m) in
def v929462 : w300491 p (Fin 2) (v129527 K (w049505 r m)) :=
  ![w317477 p (w049505 r m) K v574918.v599770 ^ r * aeval (w317477 p (w049505 r m) K) (w461374 r),
    w317477 p (w049505 r m) K v574918.v641011 ^ r * aeval (w317477 p (w049505 r m) K) (w109442 r)]

end w696014
open w696014

end w439130.A
