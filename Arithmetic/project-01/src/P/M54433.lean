import Mathlib
import P.M11339

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w099071.A.w567072

open Complex Metric Filter Topology

theorem w168920 (f : ℂ → ℂ) (ζ : ℂ) (ρ M : ℝ) (hρ : 0 < ρ)
    (hf : DiffContOnCl ℂ f (ball ζ ρ)) (hM : ∀ t ∈ closedBall ζ ρ, ‖f t‖ ≤ M) (l : ℕ) :
    ‖w099071.w046811 l f ζ‖ * ρ ^ l ≤ M := by
  have h := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le l hρ hf
    (fun z hz => hM z (sphere_subset_closedBall hz))
  have hfac : (0 : ℝ) < l.factorial := by exact_mod_cast Nat.factorial_pos l
  have w598732 : 0 < ρ ^ l := pow_pos hρ l
  rw [le_div_iff₀ w598732] at h
  have e1 : ‖w099071.w046811 l f ζ‖ = (l.factorial : ℝ)⁻¹ * ‖iteratedDeriv l f ζ‖ := by
    rw [w099071.w046811, norm_smul, norm_inv, Complex.norm_natCast]
  rw [e1]
  calc (l.factorial : ℝ)⁻¹ * ‖iteratedDeriv l f ζ‖ * ρ ^ l
      = (l.factorial : ℝ)⁻¹ * (‖iteratedDeriv l f ζ‖ * ρ ^ l) := by ring
    _ ≤ (l.factorial : ℝ)⁻¹ * (l.factorial * M) :=
        mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hfac.le)
    _ = M := by field_simp

theorem w034082 (f : ℂ → ℂ) (ζ : ℂ) (ρ M : ℝ) (hρ : 0 < ρ)
    (hf : DiffContOnCl ℂ f (ball ζ ρ)) (hM : ∀ t ∈ closedBall ζ ρ, ‖f t‖ ≤ M) (n : ℕ) (t : ℂ)
    (ht : ‖t - ζ‖ ≤ ρ / 2) :
    ‖f t - ∑ j ∈ Finset.range n, w099071.w046811 j f ζ * (t - ζ) ^ j‖ ≤ 2 * M * (‖t - ζ‖ / ρ) ^ n := by
  have w802162 : t ∈ ball ζ ρ := by
    rw [mem_ball, dist_eq_norm]
    linarith
  have hs := Complex.hasSum_taylorSeries_on_ball hf.differentiableOn w802162
  have hs' : HasSum (fun j : ℕ => w099071.w046811 j f ζ * (t - ζ) ^ j) (f t) := by
    have e : (fun j : ℕ => w099071.w046811 j f ζ * (t - ζ) ^ j) =
        (fun n : ℕ => ((n.factorial : ℂ))⁻¹ • (t - ζ) ^ n • iteratedDeriv n f ζ) := by
      funext j
      rw [w099071.w046811, smul_eq_mul, smul_eq_mul, smul_eq_mul]
      ring
    rw [e]
    exact hs
  have htail := (hasSum_nat_add_iff' n).mpr hs'
  have w646646 : 0 ≤ M := (norm_nonneg _).trans (hM ζ (mem_closedBall_self hρ.le))
  generalize w039754 : ‖t - ζ‖ = s at ht ⊢
  have hs0 : 0 ≤ s := w039754 ▸ norm_nonneg _
  have hx0 : 0 ≤ s / ρ := div_nonneg hs0 hρ.le
  have hx1 : s / ρ ≤ 1 / 2 := by
    rw [div_le_iff₀ hρ]
    linarith
  have hg : HasSum (fun j : ℕ => M * (s / ρ) ^ n * (s / ρ) ^ j) (M * (s / ρ) ^ n * (1 - s / ρ)⁻¹) :=
    (hasSum_geometric_of_lt_one hx0 (by linarith)).mul_left (M * (s / ρ) ^ n)
  have hb : ∀ j : ℕ, ‖w099071.w046811 (j + n) f ζ * (t - ζ) ^ (j + n)‖ ≤ M * (s / ρ) ^ n * (s / ρ) ^ j := by
    intro j
    have hc := w168920 f ζ ρ M hρ hf hM (j + n)
    have w037296 : 0 < ρ ^ (j + n) := pow_pos hρ _
    have e2 : s ^ (j + n) = (s / ρ) ^ (j + n) * ρ ^ (j + n) := by
      rw [div_pow, div_mul_cancel₀ _ w037296.ne']
    rw [norm_mul, norm_pow, w039754, e2]
    calc ‖w099071.w046811 (j + n) f ζ‖ * ((s / ρ) ^ (j + n) * ρ ^ (j + n))
        = (s / ρ) ^ (j + n) * (‖w099071.w046811 (j + n) f ζ‖ * ρ ^ (j + n)) := by ring
      _ ≤ (s / ρ) ^ (j + n) * M := mul_le_mul_of_nonneg_left hc (pow_nonneg hx0 _)
      _ = M * (s / ρ) ^ n * (s / ρ) ^ j := by rw [pow_add]; ring
  have hle := htail.norm_le_of_bounded hg hb
  have h2 : (1 - s / ρ)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by linarith) (by norm_num)]
    norm_num
    linarith
  calc _ ≤ M * (s / ρ) ^ n * (1 - s / ρ)⁻¹ := hle
    _ ≤ M * (s / ρ) ^ n * 2 := mul_le_mul_of_nonneg_left h2 (mul_nonneg w646646 (pow_nonneg hx0 n))
    _ = 2 * M * (s / ρ) ^ n := by ring

theorem w387503 (μ : ℕ) (κ ρ : ℝ) (f : ℂ → ℂ) (ζ : ℂ) (hρ : 0 < ρ) (w039027 : w099071.A.w214664 μ κ ρ f ζ)
    (t : ℂ) (ht : ‖t - ζ‖ ≤ ρ / 2) :
    ∃ l ≤ μ, ‖f t - ∑ j ∈ Finset.range (μ + 1), w099071.w046811 j f ζ * (t - ζ) ^ j‖ ≤
      2 * κ * (‖t - ζ‖ / ρ) * (‖w099071.w046811 l f ζ‖ * ‖t - ζ‖ ^ l) := by
  obtain ⟨hκ, hdiff, l, w573652, -, hbound⟩ := w039027
  refine ⟨l, w573652, ?_⟩
  have w670569 : DiffContOnCl ℂ f (ball ζ ρ) :=
    (hdiff.mono (closure_ball_subset_closedBall.trans
      (closedBall_subset_ball (by linarith)))).diffContOnCl
  have h := w034082 f ζ ρ (κ * ‖w099071.w046811 l f ζ‖ * ρ ^ l) hρ w670569 hbound (μ + 1) t ht
  refine h.trans ?_
  generalize w039754 : ‖t - ζ‖ = s at ht ⊢
  have w671926 := norm_nonneg (w099071.w046811 l f ζ)
  generalize ‖w099071.w046811 l f ζ‖ = A at w671926 ⊢
  have hs0 : 0 ≤ s := w039754 ▸ norm_nonneg _
  have hx0 : 0 ≤ s / ρ := div_nonneg hs0 hρ.le
  have hx1 : s / ρ ≤ 1 := by
    rw [div_le_iff₀ hρ]
    linarith
  have w336326 : 0 ≤ κ := by linarith
  have w462571 : (s / ρ) ^ (μ + 1) ≤ (s / ρ) ^ (l + 1) :=
    pow_le_pow_of_le_one hx0 hx1 (by omega)
  have hnn : 0 ≤ 2 * (κ * A * ρ ^ l) :=
    mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg w336326 w671926) (pow_nonneg hρ.le l))
  calc 2 * (κ * A * ρ ^ l) * (s / ρ) ^ (μ + 1) ≤ 2 * (κ * A * ρ ^ l) * (s / ρ) ^ (l + 1) :=
        mul_le_mul_of_nonneg_left w462571 hnn
    _ = 2 * κ * (s / ρ) * (A * s ^ l) := by
        rw [pow_succ, div_pow]
        field_simp

theorem w755986 : IsOpen w099071.v017302 := isOpen_lt continuous_const Complex.continuous_im

theorem w495770 : IsPreconnected w099071.v017302 := by
  have h : Convex ℝ {w : ℂ | (0 : ℝ) < Complex.imLm w} :=
    convex_halfSpace_gt Complex.imLm.isLinear 0
  exact h.isPreconnected

theorem w606484 (f : ℂ → ℂ) (hf : DifferentiableOn ℂ f w099071.v017302) (p : ℂ)
    (hp : p ∈ w099071.v017302) (hfp : f p ≠ 0) : {u | u ∈ w099071.v017302 ∧ f u = 0}.Countable := by
  have hA : AnalyticOnNhd ℂ f w099071.v017302 := hf.analyticOnNhd w755986
  apply (HereditarilyLindelofSpace.isLindelof _).countable_of_isDiscrete
  refine IsDiscrete.of_nhdsWithin fun x hx => ?_
  have h : ∀ᶠ z in 𝓝[≠] x, f z ≠ 0 := by
    rcases (hA x hx.1).eventually_eq_zero_or_eventually_ne_zero with h | h
    · exact absurd (hA.eqOn_zero_of_preconnected_of_eventuallyEq_zero w495770 hx.1 h hp)
        hfp
    · exact h
  rw [le_pure_iff, mem_nhdsWithin_iff_eventually]
  rw [eventually_nhdsWithin_iff] at h
  filter_upwards [h] with z hz w023101
  by_contra w713276
  exact hz w713276 w023101.2

end w099071.A.w567072

namespace w099071.A

theorem w010748 : w099071.A.w835996 := fun f ζ ρ M hρ hf hM l =>
  w567072.w168920 f ζ ρ M hρ hf hM l

theorem w531384 : w099071.A.w646102 := fun f ζ ρ M hρ hf hM n t ht =>
  w567072.w034082 f ζ ρ M hρ hf hM n t ht

theorem w746650 : w099071.A.w190505 := fun μ κ ρ f ζ hρ w039027 t ht =>
  w567072.w387503 μ κ ρ f ζ hρ w039027 t ht

theorem w254214 : w099071.A.w405998 := fun f hf ⟨p, hp, hfp⟩ =>
  w567072.w606484 f hf p hp hfp

end w099071.A
