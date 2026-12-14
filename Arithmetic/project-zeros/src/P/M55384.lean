module

public import P.M33392
import P.M65603

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace w357961
open w903466 v767560 v746865 w773256

theorem w378748 (A : v746865) : Nonempty (v622112 A) := by
  classical
  obtain ⟨f, hf, φ, hφ, hr⟩ := w079990 A
  refine ⟨{
    deg := fun S => if h : A.v968609 S then f (v500975 S h) else 0
    summable := fun t _ => w537740 t
    nonpos := fun S h => by
      have := hr _ _ (.neg (v500975 S h)); rw [map_neg, hφ] at this; simp only [dif_pos h]; linarith
    w530411 := fun S S' h h' => by
      have := hr _ _ (.add (v500975 S h) (v500975 S' h'))
      have := hr _ _ (.sub (v500975 S h) (v500975 S' h'))
      simp only [map_sub, map_add, hφ] at *
      simp only [dif_pos h, dif_pos h', dif_pos (w999643 h h'), w580082 h h']; linarith
    reindex := fun e S h => by simp only [dif_pos h, dif_pos (w807091 _ h), w787047 e h]
    act := @fun g _ _ S h => by simp only [dif_pos h, dif_pos (w450670 g h), ← w731743 g h, hf]
    step := fun U hU => by simpa only [dif_pos (w819018 hU), hφ] using hr _ _ (.step hU)
    w373349 := fun g S h hg => by
      have := hr _ _ (.w373349 hg h); rw [map_sub, hφ, hφ] at this
      simp only [dif_pos h, dif_pos (w807091 _ h)]; linarith
    cut := fun S h => by
      have := hr _ _ (.cut h); rw [map_sub, map_add, hφ, hφ, hφ] at this
      simp only [dif_pos h, dif_pos (w258868 _ h), dif_pos (w807091 _ h)]; linarith }⟩

end w357961
