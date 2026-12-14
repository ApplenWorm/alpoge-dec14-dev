import P.M74154
import P.M85996

namespace w439130.w906888
open w357961 w357961.w075803 w439130.E.w541061
open w357961.w560388 (w689164 w816080)

variable {T : w673368} {p : ℕ} [Fact p.Prime] {W : w080701.w630197 p} {A : Type} [Fintype A]

theorem w727355 (ξ : w672285 W T.n) (Z : A → w131897 → ZMod (p ^ T.n))
    (w : G.w536022 T.dep → A → v608917 p) (σ : ℝ) (s : w816080) (Y : T.V → T.ι → v608917 p) (hY : Y T.o = 0)
    (b : Bool) (x : w689164 (w667447 T.ι T.V)) :
    w914613 ξ Z w σ s Y x =
      ((up T s b x).map (G.v995607.map fun v : w300491 T => Y v.1)).eval (w130487 ξ Z w σ) := by
  have hf : (fun v : w300491 T => Y v.1) 0 = 0 := hY
  unfold w914613 up
  rw [w487245]
  congr 2
  funext a
  exact (w781989 s (fun v : w300491 T => Y v.1) hf (fun v => ((v, b) : w300491 T)) a).symm

end w439130.w906888
