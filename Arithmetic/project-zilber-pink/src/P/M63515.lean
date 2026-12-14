import P.M18539
import P.M12300
import P.M07097

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.v602443.w514021
open w357961 w357961.w075803 NumberField v896959 w439130.w906888 w439130.w906888.w682013 w357961.w904492

namespace w647684

theorem w446117 {A : v166225} (π : A.w682678) (s : A.v129527) : v749107 (w356867 (π.2 s)) = (Pair.v163401 π s, 1) := by
  simp [w356867, v749107, Pair.v163401, WittVector.constantCoeff_apply]

end w647684

open w647684 in
theorem w520436 : w647684 := by
  intro A k R H N z C π E' s w418967 hinj hoff
  have inj : Function.Injective (fun v => w910115 (N v : ZMod π.1)) :=
    w075803.w353126.w001125.comp hinj
  unfold v568159
  rw [w080701.w986345 π.1 _ _ _ E' (fun v => w910115 (N v : ZMod π.1)) (fun v => by simp) (fun v => ?_)
    (fun v => ?_), w446117, E'.w775319 hoff]
  · simp [w904492.v999155.v957874, w418967.1 v, C.w858857 v, w837720, w910115, v749107]
  · rw [inj.extend_apply, w418967.2.1 v, C.w501155 v]

end w439130.w906888.v602443.w514021
