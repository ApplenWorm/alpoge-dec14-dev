import Mathlib
import P.M16618
set_option autoImplicit false

namespace w230523

open Complex Filter Topology

theorem w259420 : w456837 := by
  intro ι _ _ E J f g hf hg hfg
  by_contra w713276
  obtain ⟨w029106, hg0⟩ := not_or.mp w713276
  obtain ⟨q, hq⟩ : ∃ q, f q ≠ 0 := by simpa using Function.ne_iff.mp w029106
  obtain ⟨q', hq'⟩ : ∃ q', g q' ≠ 0 := by simpa using Function.ne_iff.mp hg0
  set w := q' - q with hw
  set e : ℂ → ℂ := fun t => exp ((Real.pi * ‖t‖ ^ 2 * w142498 E J w / 2 : ℝ) : ℂ) with he
  set F : ℂ → ℂ := fun t => w062698 E q f (v015092 J t w) * e t with hF
  set G : ℂ → ℂ := fun t => w062698 E q g (v015092 J t w) * e t with hG
  have w995398 : Differentiable ℂ F := hf.w536605 q w
  have w779249 : Differentiable ℂ G := hg.w536605 q w
  have hFG : ∀ t, F t * G t = 0 := by
    intro t
    have h := hfg (v015092 J t w + q)
    calc F t * G t
        = (f (v015092 J t w + q) * g (v015092 J t w + q)) * (w221971 (v407895 E q (v015092 J t w) / 2) * e t) ^ 2 := by
          simp only [hF, hG, w062698]
          ring
      _ = 0 := by rw [h, zero_mul]
  have hF0 : F 0 ≠ 0 := by
    have hcs : v015092 J 0 w = 0 := by simp [v015092]
    simp only [hF, he, w062698, hcs, zero_add]
    exact mul_ne_zero (mul_ne_zero (exp_ne_zero _) hq) (exp_ne_zero _)
  have w417284 : G 1 ≠ 0 := by
    have hcs : v015092 J 1 w = w := by simp [v015092]
    have hq'' : w + q = q' := by simp [hw]
    simp only [hG, he, w062698, hcs, hq'']
    exact mul_ne_zero (mul_ne_zero (exp_ne_zero _) hq') (exp_ne_zero _)
  have w806233 : G =ᶠ[𝓝 0] 0 := by
    filter_upwards [w995398.continuous.continuousAt.eventually_ne hF0] with t ht
    exact (mul_eq_zero.mp (hFG t)).resolve_left ht
  have w118007 : AnalyticOnNhd ℂ G Set.univ := Complex.analyticOnNhd_univ_iff_differentiable.mpr w779249
  exact w417284 (w118007.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ
    (Set.mem_univ 0) w806233 (Set.mem_univ 1))

end w230523
