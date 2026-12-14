import P.M91209
import P.M33254

set_option autoImplicit false
open Topology Filter
open scoped Matrix

namespace w341306

theorem w143623 : w439130.w772194.w566298 → w866665 := by
  intro _ k A _ _ _ _ p δ W U Φ g V _ hW o w079063 w412269 w246706 h
  have H := fun y (m : y ∈ U) => hW.2 _ (𝓝 y) Φ (Φ y) fun a => (w079063 a y m).continuousAt
  have w130284 : ∀ y ∈ U, ContinuousAt (fun y => Real.log (W (Φ y) * ‖g y‖ ^ 2)) y := fun y m => by
    have c1 : ContinuousAt (fun y => W (Φ y)) y := (H y m).1
    have c2 := (c1.mul ((w412269 y m).continuousAt.norm.pow 2)).log
      (mul_ne_zero (hW.1 _).ne' (pow_ne_zero _ (norm_ne_zero_iff.2 (h y m).1)))
    exact c2
  refine ⟨⟨ContinuousOn.upperSemicontinuousOn fun y m => (w130284 y m).continuousWithinAt,
    fun y m => ⟨_, (w130284 y m).eventually (eventually_ge_nhds (sub_one_lt _))⟩⟩, fun y m => ?_⟩
  obtain ⟨-, c, c0, c2⟩ := H y m
  obtain ⟨c', c1, w915672⟩ := w311204.w437290 (w246706.continuousAt (o.mem_nhds m)) (h y m).2.1 c0
  have w905775 : ∀ᶠ z in 𝓝 y, z ∈ U := o.mem_nhds m
  obtain ⟨r, w575353, hr⟩ := Metric.eventually_nhds_iff_ball.1 (c2.and (w915672.and w905775))
  refine ⟨r, w575353, c', c1, fun z hz ψ hψ w382937 M hM => ?_⟩
  obtain ⟨s1, s2, w624511⟩ := hr z hz
  refine (s2 M hM).trans (Finset.sum_le_sum fun j _ => ?_)
  obtain ⟨f, C, a1, a2, a3⟩ := s1 (fun s => Φ (z + s • M j)) (M j ᵥ* V z) (by simp) fun a =>
    w311204.w107538 (f := fun y => Φ y a) (b := fun y i => Φ y (δ i a)) (w079063 a z w624511) ((h z w624511).2.2 a) (M j)
  exact w311204.v479243 (Ψ := fun y => W (Φ y)) hψ (M j) (fun _ => hW.1 _) (w412269 z w624511) (h z w624511).1 a1 a2 a3 w382937

end w341306
