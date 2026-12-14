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
  obtain ⟨f, hG, φ, hφ, w908846⟩ := w079990 A
  refine ⟨{
    deg := fun S => if h : A.v968609 S then f (v500975 S h) else 0
    summable := fun t S h => w537740 t h
    nonpos := fun S h => ?_
    w530411 := fun S S' h h' => ?_
    reindex := fun e S h => ?_
    act := fun g _ _ S h => ?_
    step := fun U hU => ?_
    w373349 := fun g S h hg => ?_
    cut := fun S h => ?_ }⟩
  · have := w908846 _ _ (.neg (v500975 S h))
    rw [map_neg, hφ] at this
    rw [dite_eq_left h]
    linarith
  · have h₁ := w908846 _ _ (.add (v500975 S h) (v500975 S' h'))
    have h₂ := w908846 _ _ (.sub (v500975 S h) (v500975 S' h'))
    simp only [map_sub, map_add, hφ] at h₁ h₂
    rw [dite_eq_left h, dite_eq_left h', dite_eq_left (w999643 h h'), w580082 h h']
    linarith
  · rw [dite_eq_left h, dite_eq_left (w807091 _ h), w787047 e h]
  · rw [dite_eq_left h, dite_eq_left (w450670 g h), ← w731743 g h, hG]
  · rw [dite_eq_left (w819018 hU), ← hφ]
    exact w908846 _ _ (.step hU)
  · have := w908846 _ _ (.w373349 hg h)
    rw [map_sub, hφ, hφ] at this
    rw [dite_eq_left h, dite_eq_left (w807091 _ h)]
    linarith
  · have := w908846 _ _ (.cut h)
    rw [map_sub, map_add, hφ, hφ, hφ] at this
    rw [dite_eq_left h, dite_eq_left (w807091 _ h), dite_eq_left (w258868 _ h)]
    linarith

end w357961
