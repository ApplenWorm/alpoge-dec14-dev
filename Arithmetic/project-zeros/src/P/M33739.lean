module

public import P.M62342
public import P.M79029
public import P.M87040
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.Analysis.Complex.Convex

@[expose] public section

namespace w920300.w930170

open NumberField NumberField.InfinitePlace Complex Filter Topology

namespace w058724

variable (K : Type) [Field K] [NumberField K]

theorem w315215 : ((|(discr K : ℝ)| : ℝ) : ℂ) ≠ 0 := by
  rw [ofReal_ne_zero, abs_ne_zero]
  exact_mod_cast discr_ne_zero K

noncomputable def w470266 (s : ℂ) : ℂ :=
  ((|(discr K : ℝ)| : ℝ) : ℂ) ^ (-(s / 2)) * (Gammaℝ s)⁻¹ ^ nrRealPlaces K *
    (Gammaℂ s)⁻¹ ^ nrComplexPlaces K

theorem w989352 : Differentiable ℂ (w470266 K) := by
  intro s
  have h1 : DifferentiableAt ℂ (fun s : ℂ => ((|(discr K : ℝ)| : ℝ) : ℂ) ^ (-(s / 2))) s :=
    ((differentiableAt_id.div_const 2).neg).const_cpow (Or.inl (w315215 K))
  have h2 : DifferentiableAt ℂ (fun s : ℂ => (Gammaℝ s)⁻¹ ^ nrRealPlaces K) s :=
    (differentiable_Gammaℝ_inv s).pow _
  have h3 : DifferentiableAt ℂ (fun s : ℂ => (Gammaℂ s)⁻¹ ^ nrComplexPlaces K) s :=
    (differentiable_Gammaℂ_inv s).pow _
  exact (h1.mul h2).mul h3

theorem w180505 : w470266 K 0 = 0 := by
  have h := card_add_two_mul_card_eq_rank K
  have hpos : 0 < Module.finrank ℚ K := Module.finrank_pos
  have hR : Gammaℝ 0 = 0 := Gammaℝ_eq_zero_iff.2 ⟨0, by simp⟩
  have hC : Gammaℂ 0 = 0 := by rw [Gammaℂ_def, Complex.Gamma_zero, mul_zero]
  unfold w470266
  rw [hR, hC, inv_zero]
  rcases Nat.eq_zero_or_pos (nrRealPlaces K) with h0 | h0
  · have hc : 0 < nrComplexPlaces K := by omega
    rw [zero_pow hc.ne', mul_zero]
  · rw [zero_pow h0.ne', mul_zero, zero_mul]

theorem w688789 {s : ℂ} (hs : 0 < s.re) : Gammaℂ s ≠ 0 := by
  rw [← Gammaℝ_mul_Gammaℝ_add_one]
  exact mul_ne_zero (Gammaℝ_ne_zero_of_re_pos hs)
    (Gammaℝ_ne_zero_of_re_pos (by rw [add_re, one_re]; linarith))

theorem w271190 {s : ℂ} (hs : 0 < s.re) : w470266 K s ≠ 0 := by
  have hD : ((|(discr K : ℝ)| : ℝ) : ℂ) ^ (-(s / 2)) ≠ 0 := by
    rw [Ne, cpow_eq_zero_iff]
    exact fun h => w315215 K h.1
  unfold w470266
  exact mul_ne_zero (mul_ne_zero hD (pow_ne_zero _ (inv_ne_zero (Gammaℝ_ne_zero_of_re_pos hs))))
    (pow_ne_zero _ (inv_ne_zero (w688789 hs)))

end w058724

open w058724

theorem w012975 (w512847 : w230043) (w051453 : w883580.w697485) : w740790 := by
  intro K _ _
  obtain ⟨ξ, w117084, w981180, hξ⟩ := w512847 K
  obtain ⟨W, w040182, w608196, w339715⟩ := w051453 K
  set H : ℂ → ℂ := fun s => ξ s * w470266 K s with hH
  have w830699 : Differentiable ℂ H := w117084.mul (w989352 K)
  have w152520 : H 0 = 0 := by simp [hH, w180505]
  have w796781 : ∀ s : ℂ, s ≠ 0 → dslope H 0 s = H s / s := by
    intro s hs
    rw [dslope_of_ne _ hs, slope_def_field, w152520, sub_zero, sub_zero]
  have w675658 : Differentiable ℂ (dslope H 0) :=
    differentiableOn_univ.1 ((differentiableOn_dslope Filter.univ_mem).2 w830699.differentiableOn)
  have w795422 : ∀ s : ℂ, 1 < s.re → dslope H 0 s = (s - 1) * dedekindZeta K s := by
    intro s hs
    have w936455 : 0 < s.re := by linarith
    have hs0 : s ≠ 0 := by rintro rfl; simp at w936455
    have hDs : ((|(discr K : ℝ)| : ℝ) : ℂ) ^ (s / 2) ≠ 0 := by
      rw [Ne, cpow_eq_zero_iff]
      exact fun h => w315215 K h.1
    have hR := Gammaℝ_ne_zero_of_re_pos w936455
    have hC := w688789 w936455
    rw [w796781 s hs0, hH]
    simp only
    rw [hξ s hs]
    unfold w470266
    rw [cpow_neg, inv_pow, inv_pow]
    field_simp
  have hU : IsOpen {s : ℂ | 1 / 2 < s.re} := isOpen_lt continuous_const continuous_re
  have w752705 : AnalyticOnNhd ℂ W {s : ℂ | 1 / 2 < s.re} := w040182.analyticOnNhd hU
  have w660618 : AnalyticOnNhd ℂ (dslope H 0) {s : ℂ | 1 / 2 < s.re} :=
    w675658.differentiableOn.analyticOnNhd hU
  have w000881 : dslope H 0 =ᶠ[𝓝 (2 : ℂ)] W := by
    filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds
      (show (1 : ℝ) < (2 : ℂ).re by norm_num)] with s hs
    rw [w795422 s hs, w608196 s hs]
  have heq : Set.EqOn (dslope H 0) W {s : ℂ | 1 / 2 < s.re} :=
    w660618.eqOn_of_preconnected_of_eventuallyEq w752705 (convex_halfSpace_re_gt (1 / 2)).isPreconnected
      (show (1 / 2 : ℝ) < (2 : ℂ).re by norm_num) w000881
  have w713276 : ∀ s : ℂ, 1 / 2 < s.re → dslope H 0 s ≠ 0 := fun s hs => by
    rw [heq hs]
    exact w339715 s hs
  have hrefl : ∀ s : ℂ, 0 < s.re → s.re < 1 / 2 → dslope H 0 s = 0 →
      dslope H 0 (1 - s) = 0 := by
    intro s hs hs' h
    have hs0 : s ≠ 0 := by rintro rfl; simp at hs
    have h1s : 1 - s ≠ 0 := by
      intro h'
      have := congrArg Complex.re h'
      rw [sub_re, one_re, zero_re] at this
      linarith
    rw [w796781 s hs0, div_eq_zero_iff] at h
    have w218222 : ξ s = 0 := by
      rcases h with h | h
      · exact (mul_eq_zero.1 h).resolve_right (w271190 K hs)
      · exact absurd h hs0
    rw [w796781 _ h1s]
    simp [hH, w981180, w218222]
  refine ⟨dslope H 0, w675658, w795422, ?_⟩
  intro s hs h0
  rcases lt_trichotomy s.re (1 / 2) with hlt | hmid | hgt
  · exact absurd (hrefl s hs hlt h0) (w713276 (1 - s) (by rw [sub_re, one_re]; linarith))
  · exact hmid
  · exact absurd h0 (w713276 s hgt)

end w920300.w930170
