import P.M44265
import P.M33254

set_option autoImplicit false
open Topology Filter
open scoped Matrix
open MvPolynomial Metric w439130 w439130.V.w052580 w439130.w772194

namespace w675311

theorem w143623 : w566298 → w866665 := by
  intro _ k A _ _ _ _ p δ W U Φ g V _ hW o w079063 w412269 h
  obtain ⟨w333408, hP⟩ := hW.2 U Φ V o w079063 fun y m => ⟨(h y m).2.1, (h y m).2.2⟩
  have w130284 : ∀ y ∈ U, ContinuousAt (fun y => Real.log (W (Φ y) * ‖g y‖ ^ 2)) y := fun y m =>
    ((w333408.continuousAt (o.mem_nhds m)).mul ((w412269 y m).continuousAt.norm.pow 2)).log
      (mul_ne_zero (hW.1 _).ne' (pow_ne_zero _ (norm_ne_zero_iff.2 (h y m).1)))
  refine ⟨⟨ContinuousOn.upperSemicontinuousOn fun y m => (w130284 y m).continuousWithinAt,
    fun y m => ⟨_, (w130284 y m).eventually (eventually_ge_nhds (sub_one_lt _))⟩⟩, fun y m => ?_⟩
  obtain ⟨c, c0, c2⟩ := hP y m
  obtain ⟨c', c1, w915672⟩ := w341306.w311204.w437290 (V := fun _ : v506607 p => (1 : Matrix (Fin p) (Fin p) ℂ)) (y := y)
    continuousAt_const (by simp) c0
  obtain ⟨r, w575353, hr⟩ := Metric.eventually_nhds_iff_ball.1 (c2.and (w915672.and (o.mem_nhds m)))
  refine ⟨r, w575353, c', c1, fun z hz ψ hψ w382937 M hM => ?_⟩
  obtain ⟨s1, s2, w624511⟩ := hr z hz
  refine (s2 M hM).trans (Finset.sum_le_sum fun j _ => ?_)
  obtain ⟨f, C, a1, a2, a3⟩ := s1 (M j)
  have e : M j ᵥ* (1 : Matrix (Fin p) (Fin p) ℂ) = M j := Matrix.vecMul_one _
  beta_reduce
  rw [e]
  exact w341306.w311204.v479243 (Ψ := fun y => W (Φ y)) hψ (M j) (fun _ => hW.1 _) (w412269 z w624511) (h z w624511).1 a1 a2 a3 w382937

end w675311
