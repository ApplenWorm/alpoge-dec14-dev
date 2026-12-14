import P.M41873
import P.M04935
import P.M32598
import P.M74508
import P.M77413
import P.M12200
import P.M90223
import P.M98796
import P.M40508
import P.M46422

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
namespace w399838.w814828
open w581521 w581521.w380013 w581521.w438664 w399838.Y
variable [w028937]
class w947202 : Prop where
  env : ∀ S, w790026 S
  w750059 : ∀ S, w209888.w582333 S
  w657456 : w209888.w772020
  ch : E.w253004
  hd : v541060
  w500984 : w218091
  gen : w408907
  hb : ∀ S, w165244 S
  cn : w958190.w008321
  w557745 : w958190.w301010
  ce : w958190.w259772
namespace w931005
theorem w767038 (o : w438664.w928783) : w001713 := fun s a => v132842 9 (o s a) fun R b h => w442963.w160021 s R b h a
theorem w358394 (o : w438664.w102575) : w277987 := fun s => w059283 15 (o s) fun _ b h =>
  let ⟨c, a, r, d, e⟩ := w658096.w012781 (w658096.w333840 K.v783589.w180934 K.v783589.v818239 w039537) s b (s.hH.2.1 ▸ h); ⟨c, a, r, w693945.up d, e⟩
theorem w530861 (_ : w438664.w883935) : w036056 := fun d J => ⟨(2 * d + 2 * (J + 1) ^ d + 6) * ((J + 1) ^ d + 1), w658096.w715275 d J⟩
theorem w032763 (_ : w438664.w511138) : w865747 := fun n => ⟨n * n + n + 4 + (2 * (n + 2) + 3), w658096.w732190 n⟩
theorem w292208 (o : w983227) : w824948 := fun n l H σ => v132842 9 (o n l H σ) fun R b h => w882135.w611971 o n l H σ R b h.2.2
theorem v384309 (w109143 : w851932.w851079) : w359152 := fun D => .intro (w908345 D.n (∑ i, ∑ j, ∑ k, (D.L.c k i j).natAbs))
  (b := by unfold w908345 w879939 w038366 w607228.K; infer_instance) (w814828.v384309 w109143 D fun i => Finset.single_le_sum
    (f := fun i => ∑ j, ∑ k, (D.L.c k i j).natAbs) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
end w931005
end w399838.w814828
