import P.M54382
import P.M25510
import P.M90938
import P.M61670
import P.M07370

namespace w439130.V.v817492
open w439130.V.w618655

structure w534413 : Prop where
  w727006 : w575420
  height : w426908 w332159
  root : w426908 w805659.w210951
  kernel : w426908 w606052
  inverse : w426908 w481856
  parameters : w422351
  factor : w770590
  generator : w221525
  model : w454173

variable (s : w534413) (a : ℕ)
include s

theorem w447895 {P : (ℕ → ℕ) → Prop} (h : w426908 P) (j : ℕ) : P (v538031 a (j + 1)) :=
  h a _ _ (w647303 s.w727006 j.succ_pos)

theorem w369167 (j : ℕ) : w737740 a (v538031 a (j + 2)) :=
  s.parameters a _ _ (w647303 (i := 1) s.w727006 (by omega)) (w447895 s a s.kernel 0)

theorem w184066 : v717933 a (v538031 a 3) :=
  s.generator a _ _ (w647303 (i := 2) s.w727006) (w447895 s a s.height 1)
      (w369167 s a 0)
    (s.factor a _ _ (w647303 (i := 1) s.w727006) (w447895 s a s.root 0)
        (w447895 s a s.height 0))

theorem w719377 (lift : w214750.v126221.w030355)
    (free : w972680.w556898)
    (covers : w972680.w123252) : w855058 (v538031 a 4) (w878190 a) := fun _ h =>
  s.model lift free covers a _ _ (w818837 s.w727006 h) (w447895 s a s.height 2)
      (w369167 s a 1)
    (w184066 s a) (w447895 s a s.inverse 2)

end w439130.V.v817492
