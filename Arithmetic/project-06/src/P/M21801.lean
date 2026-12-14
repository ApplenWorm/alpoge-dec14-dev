import P.M89658
import P.M40766

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w682013.v992012
open w357961 w357961.w075803 w903466 NumberField v896959
open w439130.G (w036615 w536022)
open w357961.w560388 (w689164)

theorem w707226 : w305207 := by
  intro w167635 w908846 A n ι _ _ K dep
  refine ⟨fun z s t b => ?_, fun U x hU => ?_⟩
  · intro P hP E hE h hh
    have hL := w167635 K.S P (w346892 K dep z) E hP (((w908846 K).2 dep z z).2.2.2.2.1 P) hE
    change ((A.v163401 P).act.hom h).app Unit ((K.S.v749107 (w346892 K dep z) (G.wt dep s t) P E).step b) =
      (K.S.v749107 (w346892 K dep z) (G.wt dep s t) P E).step b
    rw [← w058570.w372066, ← w058570.v050755, hL.fix _ h hh]
  · intro P hP E hE h hh
    induction x with
    | atom i => exact hU i P hP E hE h hh
    | sup x y ihx ihy =>
      change ((A.v163401 P).act.hom h).app Unit (x.eval _ ⊔ y.eval _) = x.eval _ ⊔ y.eval _
      rw [v747052.Hom.w107827, ihx, ihy]
    | inf x y ihx ihy =>
      change ((A.v163401 P).act.hom h).app Unit (x.eval _ ⊓ y.eval _) = x.eval _ ⊓ y.eval _
      rw [v747052.Hom.w102243, ihx, ihy]

end w439130.w906888.w682013.v992012
