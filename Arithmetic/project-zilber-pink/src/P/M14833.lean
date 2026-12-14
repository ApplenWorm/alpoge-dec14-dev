import Mathlib
import P.M91851

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w099071.P.w171634

open Filter Topology UpperHalfPlane Metric Polynomial
open scoped MatrixGroups

noncomputable section

theorem w438818 {t : ℂ} (ht : t ≠ 0) {M : ℕ} (hM : M ≠ 0) {c : ℝ} (hc : 0 ≤ c)
    (htc : ‖t‖ < c ^ M) : ∃ s : ℂ, s ^ M = t ∧ s ≠ 0 ∧ ‖s‖ < c := by
  refine ⟨t ^ ((M : ℂ)⁻¹), Complex.cpow_nat_inv_pow t hM, ?_, ?_⟩
  · intro h
    apply ht
    rw [← Complex.cpow_nat_inv_pow t hM, h, zero_pow hM]
  · by_contra h
    push_neg at h
    have h2 := pow_le_pow_left₀ hc h M
    rw [← norm_pow, Complex.cpow_nat_inv_pow t hM] at h2
    linarith

theorem w571671 {w288486 : ℝ} (hρ : 0 < w288486) {M : ℕ} (hM : M ≠ 0) (Y : ℝ) {t : ℂ} (ht : t ≠ 0)
    (htc : ‖t‖ < (w288486 * Real.exp (-2 * Real.pi * Y)) ^ M) :
    ∃ u : ℂ, ((w288486 : ℂ) * w221971 u) ^ M = t ∧ 0 ≤ u.re ∧ u.re ≤ 1 ∧ Y < u.im := by
  obtain ⟨s, hs, hs0, w890153⟩ := w438818 ht hM (by positivity) htc
  have w770969 : (w288486 : ℂ) ≠ 0 := by exact_mod_cast hρ.ne'
  have hq : s / w288486 ≠ 0 := div_ne_zero hs0 w770969
  obtain ⟨u, hu, w186312, w640889, w588651⟩ := w167525 hq
  refine ⟨u, ?_, w186312, w640889, ?_⟩
  · rw [hu, mul_div_cancel₀ _ w770969, hs]
  · rw [w588651]
    have h1 : ‖s / w288486‖ < Real.exp (-2 * Real.pi * Y) := by
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hρ, div_lt_iff₀ hρ, mul_comm]
      exact w890153
    have h2 : Real.log ‖s / w288486‖ < -2 * Real.pi * Y := by
      rw [Real.log_lt_iff_lt_exp (norm_pos_iff.mpr hq)]
      exact h1
    rw [lt_div_iff₀ (by positivity)]
    linarith

theorem w758034 {w288486 : ℝ} (h0 : 0 < w288486) (h1 : w288486 ≤ 1) {M : ℕ} (hM : M ≠ 0) {q : ℂ}
    (hq : ‖q‖ ≤ 1) : ‖((w288486 : ℂ) * q) ^ M‖ ≤ w288486 := by
  have hn : ‖(w288486 : ℂ) * q‖ ≤ w288486 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos h0]
    calc w288486 * ‖q‖ ≤ w288486 * 1 := mul_le_mul_of_nonneg_left hq h0.le
      _ = w288486 := mul_one _
  rw [norm_pow]
  exact (pow_le_of_le_one (norm_nonneg _) (hn.trans h1) hM).trans hn

theorem w406814 {z0 : ℂ} (w333658 : z0 ∈ v017302) : AnalyticAt ℂ (fun t => w478872 (z0 + t)) 0 := by
  have h : AnalyticAt ℂ w478872 (z0 + 0) := by
    rw [add_zero]
    exact w099071.J.w191729.1.1.analyticAt (w099071.A.w567072.w755986.mem_nhds w333658)
  exact h.comp (analyticAt_const.add analyticAt_id)

theorem w036643 {z0 : ℂ} {r : ℝ} (hr : r ≤ z0.im) : ball z0 r ⊆ v017302 := by
  intro w hw
  rw [mem_ball, dist_eq_norm] at hw
  have h := Complex.abs_im_le_norm (w - z0)
  rw [Complex.sub_im] at h
  show 0 < w.im
  linarith [neg_abs_le (w.im - z0.im)]

theorem w231531 {z0 : ℂ} (w333658 : z0 ∈ v017302) :
    w278384 (w686204.w401006 (fun t => w478872 (z0 + t)) (w406814 w333658)) 1 := by
  intro p hp w000881
  have hfA := w686204.w638082 (fun t => w478872 (z0 + t)) (w406814 w333658)
  have hf1 : v688623 (1 : v129527) =ᶠ[𝓝 0] 1 := w847654 _ _ rfl
  have h2 : ∀ᶠ t in 𝓝 (0 : ℂ), p.eval (w478872 (z0 + t)) = 0 := by
    filter_upwards [w000881, hfA, hf1] with t h1 h2 h3
    have h2' : v688623 (w686204.w401006 (fun t => w478872 (z0 + t)) (w406814 w333658)) t =
      w478872 (z0 + t) := h2
    have w977972 : v688623 (1 : v129527) t = 1 := h3
    rw [h2', w977972] at h1
    simpa using h1
  obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff.mp h2
  have hr : 0 < min ε z0.im := lt_min hε w333658
  refine w297859 w099071.J.w191729 isOpen_ball (w036643 (min_le_right _ _))
    ⟨z0, mem_ball_self hr⟩ ((Polynomial.finite_setOf_isRoot hp).subset ?_)
  rintro _ ⟨w, hw, rfl⟩
  have h := hb (show dist (w - z0) 0 < ε by
    rw [dist_zero_right, ← dist_eq_norm]
    exact lt_of_lt_of_le hw (min_le_left _ _))
  rw [add_sub_cancel] at h
  exact h

theorem w184220 (w : ℂ) : w091073 1 w = w := by simp [w091073]

theorem w915058 (w137321 : w740084) : w420963 := by
  classical
  intro n V i hi z0 w333658
  have hJ1 := w099071.J.w191729
  set A := w686204.w401006 (fun t => w478872 (z0 + t)) (w406814 w333658) with w948971
  obtain ⟨M, w236140, -, w359813⟩ := v537254 w137321 V i hi A 1 (w231531 w333658)
  have w646646 : (M : ℕ) ≠ 0 := PNat.ne_zero M
  have hfA := w686204.w638082 (fun t => w478872 (z0 + t)) (w406814 w333658)
  have hf1 : v688623 (1 : v129527) =ᶠ[𝓝 0] 1 := w847654 _ _ rfl
  obtain ⟨w873955, w316566, hb1⟩ := Metric.eventually_nhds_iff.mp (hfA.and hf1)
  obtain ⟨w916073, -, w594193⟩ := w523493 (lt_min one_pos (half_pos w333658))
  set w223984 := max w236140 w916073 with w389297
  set w288486 := Real.exp (-2 * Real.pi * w223984) with w175240
  have w653026 : w288486 < min 1 (z0.im / 2) := w594193 w223984 (le_max_right _ _)
  have w401770 : 0 < w288486 := Real.exp_pos _
  have w677042 : w288486 ≤ 1 := (lt_of_lt_of_le w653026 (min_le_left _ _)).le
  have w660273 : w288486 < z0.im / 2 := lt_of_lt_of_le w653026 (min_le_right _ _)
  set w806037 : ℂ → ℂ := fun q => z0 + ((w288486 : ℂ) * q) ^ (M : ℕ) with w572261
  have w366310 : DifferentiableOn ℂ w806037 (ball 0 1) :=
    ((differentiable_const _).add (((differentiable_const _).mul differentiable_id).pow _)).differentiableOn
  have w387345 : ∀ q ∈ ball (0 : ℂ) 1, ‖((w288486 : ℂ) * q) ^ (M : ℕ)‖ ≤ w288486 := fun q hq =>
    w758034 w401770 w677042 w646646 (by rw [mem_ball, dist_zero_right] at hq; exact hq.le)
  obtain ⟨w469781, w866076, w804653⟩ := w359813 w223984 (le_max_left _ _) 0 w806037 w366310
    ⟨‖z0‖ + 1, fun q hq => (norm_add_le _ _).trans (by linarith [w387345 q hq])⟩
    ⟨z0.im / 2, half_pos w333658, fun q hq => by
      have h1 := Complex.abs_im_le_norm (((w288486 : ℂ) * q) ^ (M : ℕ))
      have h2 := neg_abs_le (((w288486 : ℂ) * q) ^ (M : ℕ)).im
      simp only [w572261, Complex.add_im]
      linarith [w387345 q hq]⟩
  obtain ⟨w844017, w706453⟩ := w895016 hJ1 w469781 V.G
  set w056195 := max w844017 1 with w416002
  set ρ := min w873955 ((w288486 * Real.exp (-2 * Real.pi * w056195)) ^ (M : ℕ)) with w782590
  have w083854 : 0 < ρ := lt_min w316566 (by positivity)
  have w123418 : ρ ≤ (w288486 * Real.exp (-2 * Real.pi * w056195)) ^ (M : ℕ) := min_le_right _ _
  have w211779 : ∀ β ∈ w469781, ∀ u : ℂ, β.β u i = z0 + ((w288486 : ℂ) * w221971 u) ^ (M : ℕ) := by
    intro β hβ u
    obtain ⟨he, hφ, -⟩ := w866076 β hβ
    simp [w558414.β, he, hφ, w572261]
  have w309297 : ∀ β ∈ w469781, ∀ w : ℂ, 0 < ‖w - z0‖ → ‖w - z0‖ < ρ → ∃ u ∈ v017302, β.β u i = w := by
    intro β hβ w hw0 hw
    obtain ⟨u, hu, -, -, w588651⟩ := w571671 w401770 w646646 w056195 (norm_pos_iff.mp hw0) (lt_of_lt_of_le hw w123418)
    refine ⟨u, show 0 < u.im by linarith [le_max_right w844017 1], ?_⟩
    rw [w211779 β hβ u, hu]
    ring
  have w257393 : ∀ β ∈ w469781, ∀ u : ℂ, w056195 ≤ u.im → w289926 (β.β u) ∈ V.V → Over β V := by
    intro β hβ u hu hV
    refine w167382 V β i (fun k hk => ?_) ?_ (w706453 β hβ u (le_trans (le_max_left _ _) hu) hV)
    · obtain ⟨-, -, hc⟩ := w866076 β hβ
      obtain ⟨he, w, hw⟩ := hc k hk
      exact ⟨he, w, fun u _ => by simp [w558414.β, he, hw]⟩
    · let U : Set ℂ := ball z0 ρ ∩ {z0}ᶜ
      have hUo : IsOpen U := isOpen_ball.inter isOpen_compl_singleton
      have w959747 : U ⊆ v017302 := fun w hw => w036643 (r := ρ) (by
        have h1 : (w288486 * Real.exp (-2 * Real.pi * w056195)) ^ (M : ℕ) ≤ w288486 * Real.exp (-2 * Real.pi * w056195) :=
          pow_le_of_le_one (by positivity) (by
            have : Real.exp (-2 * Real.pi * w056195) ≤ 1 := by
              rw [Real.exp_le_one_iff]
              nlinarith [Real.pi_pos, le_max_right w844017 1]
            nlinarith) w646646
        have h2 : w288486 * Real.exp (-2 * Real.pi * w056195) ≤ w288486 := by
          have : Real.exp (-2 * Real.pi * w056195) ≤ 1 := by
            rw [Real.exp_le_one_iff]
            nlinarith [Real.pi_pos, le_max_right w844017 1]
          nlinarith
        linarith) hw.1
      have hUne : U.Nonempty := by
        refine ⟨z0 + ((ρ / 2 : ℝ) : ℂ), ?_, ?_⟩
        · rw [mem_ball, dist_eq_norm, add_sub_cancel_left, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos (half_pos w083854)]
          linarith
        · intro h
          have h' : ((ρ / 2 : ℝ) : ℂ) = 0 := by
            have := congrArg (fun x => x - z0) (Set.mem_singleton_iff.mp h)
            simpa using this
          have : ρ / 2 = 0 := by exact_mod_cast h'
          linarith
      refine (w297859 hJ1 hUo w959747 hUne).mono (Set.image_mono ?_)
      intro w hw
      have hw1 : ‖w - z0‖ < ρ := by rw [← dist_eq_norm]; exact hw.1
      have hw0 : 0 < ‖w - z0‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hw.2)
      obtain ⟨u, hu, w522971⟩ := w309297 β hβ w hw0 hw1
      exact ⟨u, hu, w522971⟩
  refine ⟨ρ, w083854, ↑(w469781.filter (fun β => Over β V)), Finset.finite_toSet _,
    fun β hβ => (Finset.mem_filter.mp hβ).2, ?_, fun β hβ => w309297 β (Finset.mem_filter.mp hβ).1⟩
  intro z hz hV w167897 hzi
  obtain ⟨u, hu, w186312, w640889, w588651⟩ :=
    w571671 w401770 w646646 w056195 (norm_pos_iff.mp w167897) (lt_of_lt_of_le hzi w123418)
  have w020529 : u ∈ R := ⟨w186312, w640889, by linarith [le_max_right w844017 1]⟩
  have hu0 : 0 < u.im := by linarith [le_max_right w844017 1]
  have hq : w221971 (u + Complex.I * w223984) ^ (M : ℕ) = z i - z0 := by rw [w556472, ← w175240, hu]
  have ht : dist (z i - z0) 0 < w873955 := by
    rw [dist_zero_right]
    exact lt_of_lt_of_le hzi (min_le_left _ _)
  obtain ⟨hA1, hB1⟩ := hb1 ht
  have w888057 : v688623 A (z i - z0) = w478872 (z0 + (z i - z0)) := hA1
  have w820070 : v688623 (1 : v129527) (z i - z0) = 1 := hB1
  obtain ⟨β, hβ, hg⟩ := w804653 z hz hV u hu0 (by rw [hq, w820070]; exact one_ne_zero)
    (by rw [hq, w888057, w820070, div_one, add_sub_cancel])
  choose g hg' using hg
  let γ : Fin n → SL(2, ℤ) := fun k => if h : k = i then 1 else g k h
  have w554253 : z = v089970 γ (β.β u) := by
    funext k
    by_cases hk : k = i
    · subst hk
      simp only [v089970, γ, dif_pos rfl, w184220]
      rw [w211779 β hβ u, hu]
      ring
    · simp only [v089970, γ, dif_neg hk]
      exact hg' k hk
  have w934321 : w289926 (β.β u) ∈ V.V := by
    rw [← w732839 hJ1 γ (fun k => w857373 β hu0 k), ← w554253]
    exact hV
  refine ⟨β, Finset.mem_filter.mpr ⟨hβ, w257393 β hβ u w588651.le w934321⟩, u, w020529, γ, by simp [γ], w554253⟩

end

end w099071.P.w171634
