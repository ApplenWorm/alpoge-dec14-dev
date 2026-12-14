import Mathlib
import P.M59757
set_option autoImplicit false

namespace w810138.w468798

open Filter Topology

private lemma w584378 {ι : Type} {f : (ι → ℂ) → ℂ} (hf : Continuous f)
    (hq : ∀ y : ι → ℚ, f (fun i => (y i : ℂ)) = 0) (x : ι → ℝ) : f (fun i => (x i : ℂ)) = 0 := by
  have hd : DenseRange (Pi.map fun (_ : ι) (r : ℚ) => (r : ℝ)) :=
    DenseRange.piMap fun _ => Rat.denseRange_cast
  have hc : Continuous fun x : ι → ℝ => f (fun i => (x i : ℂ)) :=
    hf.comp (continuous_pi fun i => Complex.continuous_ofReal.comp (continuous_apply i))
  have h := hd.equalizer hc continuous_const (funext fun y => by simpa [Pi.map] using hq y)
  exact congrFun h x

theorem w678932 : w449480 := by
  intro ι _ f hf hq y
  have w688553 := w584378 (continuousOn_univ.1 hf.continuousOn) hq
  set p : ι → ℂ := fun i => ((y i).re : ℂ)
  set q : ι → ℂ := fun i => ((y i).im : ℂ)
  set g : ℂ → ℂ := fun ζ => f (p + ζ • q)
  have hg : AnalyticOnNhd ℂ g Set.univ := fun ζ _ =>
    (hf _ (Set.mem_univ _)).comp (analyticAt_const.add (analyticAt_id.smul analyticAt_const))
  have hg0 : ∀ t : ℝ, g t = 0 := by
    intro t
    have h := w688553 fun i => (y i).re + t * (y i).im
    convert h using 2
    ext i
    simp [p, q]
  have hlim : Tendsto (fun n : ℕ => (1 : ℂ) / ((n : ℂ) + 1)) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨tendsto_one_div_add_atTop_nhds_zero_nat, Eventually.of_forall ?_⟩
    intro n
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff, one_div, inv_eq_zero]
    exact_mod_cast Nat.succ_ne_zero n
  have w450980 : ∃ᶠ z in 𝓝[≠] (0 : ℂ), g z = 0 := by
    refine hlim.frequently (Frequently.of_forall fun n => ?_)
    have h := hg0 (1 / ((n : ℝ) + 1))
    push_cast at h
    exact h
  have h0 := hg.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ
    (Set.mem_univ 0) w450980 (Set.mem_univ Complex.I)
  have hy : p + Complex.I • q = y := by
    ext i
    simp only [p, q, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [mul_comm]
    exact Complex.re_add_im (y i)
  simpa [g, hy] using h0

end w810138.w468798
