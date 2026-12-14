import P.M26994
import P.M85140
import P.M40265

namespace w439130.w902588.w880667

open Module v581810
open scoped Classical NNReal

theorem w588886.fin (cl : w325526) {L : Type} [Field L] (S : w753444 L) (n : ℤ) (E : ∀ i, v211053 L (S.K i)) :
    Module.Finite L (S.w380327 n E) :=
  have : Module.Finite L (Submodule.pi Set.univ fun i => (S.X i).R n (n • S.w426872 i + E i)) :=
    Module.Finite.iff_fg.2 (Submodule.fg_pi fun _ => Module.Finite.iff_fg.1 (cl.w581873 _ _ _))
  Submodule.finiteDimensional_of_le (S₂ := Submodule.pi Set.univ fun i => (S.X i).R n (n • S.w426872 i + E i))
    (Submodule.span_le.2 fun _ hq i _ => hq.1 i)

theorem w262674 : w375869 := by
  intro cl sk w733344 L _ S n E T hE h1 h2 h3
  have dg : ∀ i, (n • (S.X i).K + (n • S.w426872 i + E i)).v957260 = n * S.d i + (E i).v957260 := fun i => by
    rw [← add_assoc, ← smul_add, v211053.w763942, v211053.w276862, w753444.d]
  refine ⟨w588886.fin cl S n E, (w733344 L S ((-1) ^ n) _ (fun β => S.gen β ^ n) T (by rw [← mul_zpow]; simp)
    (fun β hβ => ⟨zpow_ne_zero _ ((sk L S).2.2.1 β).1, ?_⟩) h2 (fun i hi => ?_) fun i hi => ?_).trans
    (Finset.sum_congr rfl fun i _ => ?_)⟩
  · rw [β.2.w674486 cl.w633397 ((sk L S).2.2.1 β).1, ((sk L S).2.2.1 β).2]
    simp [hE β hβ, mul_add]
  · rw [dg, (h1 i hi).1, (h1 i hi).2.1]
    have := (h1 i hi).2.2
    omega
  · rw [dg]
    linarith [h3 i hi]
  · rw [dg]
    ring

end w439130.w902588.w880667
