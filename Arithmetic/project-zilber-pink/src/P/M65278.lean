import Mathlib
import P.M76459

set_option autoImplicit false

namespace w581521.W

open Metric Complex


theorem w655177 (H : ℂ → ℂ) (t A : ℝ) (ht : 0 < t) (hA : 0 < A)
    (hd : DifferentiableOn ℂ H (ball 0 t)) (h0 : H 0 = 0) (hA' : ‖deriv H 0‖ = A)
    (hb : ∀ u ∈ ball (0:ℂ) t, ‖H u‖ ≤ 2 * A * t) :
    ball (0:ℂ) (A * t / 40) ⊆ H '' ball 0 t := by
  obtain ⟨a, ha⟩ : ∃ a, a = deriv H 0 := ⟨_, rfl⟩
  have w597254 : HasDerivAt H a 0 := ha ▸ (hd.differentiableAt (ball_mem_nhds 0 ht)).hasDerivAt
  obtain ⟨K, hK⟩ : ∃ K : ℂ → ℂ, K = fun u => H u - a * u := ⟨_, rfl⟩
  have w243701 : DifferentiableOn ℂ K (ball 0 t) := hK ▸ hd.sub (by fun_prop)
  have hK0 : K 0 = 0 := by simp [hK, h0]
  have w584411 : deriv K 0 = 0 := by
    have : HasDerivAt K (a - a * 1) 0 := hK ▸ w597254.sub ((hasDerivAt_id (0:ℂ)).const_mul a)
    rw [this.deriv]; ring
  have w594884 : ∀ u ∈ ball (0:ℂ) t, ‖K u‖ ≤ 3 * A * t := by
    intro u hu
    have hu' : ‖u‖ < t := mem_ball_zero_iff.mp hu
    have h1 : ‖a * u‖ ≤ A * t := by
      rw [norm_mul, ha, hA']; exact mul_le_mul_of_nonneg_left hu'.le hA.le
    have h2 : ‖K u‖ ≤ ‖H u‖ + ‖a * u‖ := by rw [hK]; exact norm_sub_le _ _
    linarith [hb u hu]
  obtain ⟨G, hG⟩ : ∃ G : ℂ → ℂ, G = dslope K 0 := ⟨_, rfl⟩
  have w779249 : DifferentiableOn ℂ G (ball 0 t) :=
    hG ▸ (Complex.differentiableOn_dslope (ball_mem_nhds 0 ht)).mpr w243701
  have w736210 : G 0 = 0 := by rw [hG, dslope_same, w584411]
  have w075897 : ∀ u ∈ ball (0:ℂ) t, ‖G u‖ ≤ 3 * A := by
    intro u hu
    have := Complex.norm_dslope_le_div_of_mapsTo_ball w243701 (R₂ := 3 * A * t) (fun v w573381 => by
      rw [mem_closedBall, hK0, dist_zero_right]; exact w594884 v w573381) hu
    rw [hG]; calc _ ≤ 3 * A * t / t := this
      _ = 3 * A := by field_simp
  have w688451 : ∀ u ∈ ball (0:ℂ) t, ‖dslope G 0 u‖ ≤ 3 * A / t := fun u hu =>
    Complex.norm_dslope_le_div_of_mapsTo_ball w779249 (fun v w573381 => by
      rw [mem_closedBall, w736210, dist_zero_right]; exact w075897 v w573381) hu
  have hKu : ∀ u ∈ ball (0:ℂ) t, ‖K u‖ ≤ ‖u‖ ^ 2 * (3 * A / t) := by
    intro u hu
    have e1 := sub_smul_dslope K 0 u
    have e2 := sub_smul_dslope G 0 u
    rw [hK0, sub_zero, sub_zero, smul_eq_mul, ← hG] at e1
    rw [w736210, sub_zero, sub_zero, smul_eq_mul] at e2
    rw [← e1, ← e2, norm_mul, norm_mul, pow_two, mul_assoc]
    gcongr
    exact w688451 u hu
  have w825584 : ∀ u ∈ sphere (0:ℂ) (t / 10), A * t / 20 ≤ ‖H u - H 0‖ := by
    intro u hu
    have w916552 : ‖u‖ = t / 10 := by simpa using hu
    have w108786 : u ∈ ball (0:ℂ) t := mem_ball_zero_iff.mpr (by rw [w916552]; linarith)
    have hk := hKu u w108786
    rw [w916552] at hk
    have hsplit : H u - H 0 = a * u + K u := by rw [hK, h0]; ring
    have hau : ‖a * u‖ = A * (t / 10) := by rw [norm_mul, ha, hA', w916552]
    have w631905 : ‖a * u‖ ≤ ‖a * u + K u‖ + ‖K u‖ := by
      calc ‖a * u‖ = ‖(a * u + K u) - K u‖ := by ring_nf
        _ ≤ _ := norm_sub_le _ _
    have hk' : (t / 10) ^ 2 * (3 * A / t) = 3 * A * t / 100 := by field_simp; ring
    rw [hsplit]
    nlinarith
  have hdc : DiffContOnCl ℂ H (ball (0:ℂ) (t / 10)) := by
    apply DifferentiableOn.diffContOnCl
    rw [closure_ball _ (by positivity)]
    exact hd.mono (closedBall_subset_ball (by linarith))
  have ha0 : a ≠ 0 := by intro h; rw [← ha, h, norm_zero] at hA'; linarith
  have w450980 : ∃ᶠ z in nhds (0:ℂ), H z ≠ H 0 :=
    ((w597254.eventually_ne ha0).frequently).filter_mono nhdsWithin_le_nhds
  have hball := hdc.ball_subset_image_closedBall (by positivity) w825584 w450980
  rw [h0, show A * t / 20 / 2 = A * t / 40 by ring] at hball
  exact hball.trans (Set.image_mono (closedBall_subset_ball (by linarith)))

theorem w359969 (h : ℂ → ℂ) (r : ℝ) (hr : 0 < r) (hd : DifferentiableOn ℂ h (ball 0 r))
    (h0 : deriv h 0 ≠ 0) : ∃ z₁ : ℂ, ∃ t : ℝ, 0 < t ∧ ball z₁ t ⊆ ball 0 r ∧
      r / 2 * ‖deriv h 0‖ ≤ 2 * t * ‖deriv h z₁‖ ∧ ∀ z ∈ ball z₁ t, ‖deriv h z‖ ≤ 2 * ‖deriv h z₁‖ := by
  have hcont : ContinuousOn (deriv h) (ball 0 r) := (hd.deriv isOpen_ball).continuousOn
  have hsub : closedBall (0:ℂ) (r / 2) ⊆ ball 0 r := closedBall_subset_ball (by linarith)
  have hφ : ContinuousOn (fun z : ℂ => (r / 2 - ‖z‖) * ‖deriv h z‖) (closedBall 0 (r / 2)) :=
    (continuousOn_const.sub continuous_norm.continuousOn).mul (hcont.mono hsub).norm
  have w360128 : (0:ℂ) ∈ closedBall (0:ℂ) (r / 2) := mem_closedBall_self (by linarith)
  obtain ⟨z₁, hz₁, hmax⟩ := (isCompact_closedBall (0:ℂ) (r / 2)).exists_isMaxOn ⟨0, w360128⟩ hφ
  have hle : (r / 2 - ‖(0:ℂ)‖) * ‖deriv h 0‖ ≤ (r / 2 - ‖z₁‖) * ‖deriv h z₁‖ := hmax w360128
  rw [norm_zero, sub_zero] at hle
  have hpos : 0 < r / 2 * ‖deriv h 0‖ := mul_pos (by linarith) (norm_pos_iff.mpr h0)
  have w667926 : ‖z₁‖ < r / 2 := by
    by_contra hc; push_neg at hc
    have : (r / 2 - ‖z₁‖) * ‖deriv h z₁‖ ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) (norm_nonneg _)
    linarith
  have hnorm : ∀ z ∈ ball z₁ ((r / 2 - ‖z₁‖) / 2), ‖z‖ < ‖z₁‖ + (r / 2 - ‖z₁‖) / 2 := by
    intro z hz
    rw [mem_ball, dist_eq_norm] at hz
    calc ‖z‖ = ‖z₁ + (z - z₁)‖ := by ring_nf
      _ ≤ ‖z₁‖ + ‖z - z₁‖ := norm_add_le _ _
      _ < _ := by linarith
  refine ⟨z₁, (r / 2 - ‖z₁‖) / 2, by linarith, fun z hz => ?_, by linarith, fun z hz => ?_⟩
  · have := hnorm z hz
    exact mem_ball_zero_iff.mpr (by linarith)
  · have w815141 := hnorm z hz
    have w172296 : z ∈ closedBall (0:ℂ) (r / 2) := mem_closedBall_zero_iff.mpr (by linarith)
    have hm : (r / 2 - ‖z‖) * ‖deriv h z‖ ≤ (r / 2 - ‖z₁‖) * ‖deriv h z₁‖ := hmax w172296
    have ht' : 0 < (r / 2 - ‖z₁‖) / 2 := by linarith
    have h3 : (r / 2 - ‖z₁‖) / 2 * ‖deriv h z‖ ≤ (r / 2 - ‖z‖) * ‖deriv h z‖ :=
      mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    nlinarith

theorem w940025 (g h : ℂ → ℂ) (r ρ : ℝ) (n : ℕ) (w₀ : ℂ)
    (hg : ∀ z ∈ ball (0:ℂ) r, g z = g 0 * exp (h z))
    (w423081 : ∀ v, {s ∈ ball (0 : ℂ) r | g s = v}.encard ≤ n)
    (w102701 : ball w₀ ρ ⊆ h '' ball 0 r) : ρ ≤ 2 * Real.pi * n := by
  by_contra hc; push_neg at hc
  have w167635 : ∀ k : Fin (n + 1), ∃ s ∈ ball (0:ℂ) r, h s = w₀ + 2 * Real.pi * I * ((k : ℕ) : ℂ) := by
    intro k
    apply w102701
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left]
    have hn : ‖(2 * Real.pi * I * ((k : ℕ) : ℂ) : ℂ)‖ = 2 * Real.pi * (k : ℕ) := by
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, Complex.norm_natCast, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le]; norm_num
    rw [hn]
    have hk : ((k : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.lt_succ_iff.mp k.2
    have := Real.pi_pos
    nlinarith
  choose s hs w136683 using w167635
  have h2 : (2 * Real.pi * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
  have hinj : Function.Injective s := by
    intro k l w794563
    have e := congrArg h w794563
    rw [w136683, w136683] at e
    have e' : ((k : ℕ) : ℂ) = ((l : ℕ) : ℂ) := mul_left_cancel₀ h2 (add_left_cancel e)
    exact Fin.ext (by exact_mod_cast e')
  have hsub : ((Finset.univ.image s : Finset ℂ) : Set ℂ) ⊆ {z ∈ ball (0:ℂ) r | g z = g 0 * exp w₀} := by
    intro z hz
    simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at hz
    obtain ⟨k, rfl⟩ := hz
    refine ⟨hs k, ?_⟩
    rw [hg _ (hs k), w136683, Complex.exp_add,
      show (2 * Real.pi * I * ((k : ℕ) : ℂ)) = ((k : ℕ) : ℂ) * (2 * Real.pi * I) by ring,
      Complex.exp_nat_mul_two_pi_mul_I, mul_one]
  have := (Set.encard_le_encard hsub).trans (w423081 (g 0 * exp w₀))
  rw [Set.encard_coe_eq_coe_finsetCard, Finset.card_image_of_injective _ hinj, Finset.card_univ,
    Fintype.card_fin] at this
  norm_cast at this
  omega

theorem w661962 (g : ℂ → ℂ) (r : ℝ) (hg : DifferentiableOn ℂ g (ball 0 r))
    (w713276 : ∀ s ∈ ball (0:ℂ) r, g s ≠ 0) : ∃ h : ℂ → ℂ,
      (∀ z ∈ ball (0:ℂ) r, HasDerivAt h (deriv g z / g z) z) ∧ ∀ z ∈ ball (0:ℂ) r, g z = g 0 * exp (h z) := by
  have hf : DifferentiableOn ℂ (fun z => deriv g z / g z) (ball 0 r) :=
    (hg.deriv isOpen_ball).div hg w713276
  obtain ⟨h₁, hh₁⟩ := hf.isExactOn_ball
  refine ⟨fun z => h₁ z - h₁ 0, fun z hz => (hh₁ z hz).sub_const _, ?_⟩
  have hq : ∀ z ∈ ball (0:ℂ) r, HasDerivAt (fun z => g z * exp (-h₁ z)) 0 z := by
    intro z hz
    have w101753 : HasDerivAt g (deriv g z) z := (hg.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
    have he := ((hh₁ z hz).neg).cexp
    convert w101753.mul he using 1
    field_simp [w713276 z hz]; ring
  have hconst : ∀ z ∈ ball (0:ℂ) r, g z * exp (-h₁ z) = g 0 * exp (-h₁ 0) := by
    intro z hz
    have h0 : (0:ℂ) ∈ ball (0:ℂ) r := by
      have := mem_ball_zero_iff.mp hz; exact mem_ball_self (lt_of_le_of_lt (norm_nonneg _) this)
    have := (convex_ball (0:ℂ) r).norm_image_sub_le_of_norm_deriv_le (C := 0)
      (fun x hx => (hq x hx).differentiableAt) (fun x hx => by rw [(hq x hx).deriv, norm_zero]) h0 hz
    rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at this
    exact this
  intro z hz
  have e := hconst z hz
  calc g z = g z * exp (-h₁ z) * exp (h₁ z) := by
        rw [mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
    _ = g 0 * exp (-h₁ 0) * exp (h₁ z) := by rw [e]
    _ = g 0 * exp (h₁ z - h₁ 0) := by rw [mul_assoc, ← Complex.exp_add]; ring_nf

theorem w515233 : w119352 := by
  refine ⟨1280, fun g r n hr hg w713276 w423081 => ?_⟩
  obtain ⟨h, hh, hgh⟩ := w661962 g r hg w713276
  have w143579 : ∀ z ∈ ball (0:ℂ) r, HasDerivAt h (deriv h z) z :=
    fun z hz => (hh z hz).differentiableAt.hasDerivAt
  have hd : DifferentiableOn ℂ h (ball 0 r) :=
    fun z hz => (hh z hz).differentiableAt.differentiableWithinAt
  have h0 : (0:ℂ) ∈ ball (0:ℂ) r := mem_ball_self hr
  rw [← (hh 0 h0).deriv]
  by_cases hz : deriv h 0 = 0
  · rw [hz, norm_zero, mul_zero]; positivity
  obtain ⟨z₁, t, ht, hsub, hA, w700477⟩ := w359969 h r hr hd hz
  have hpos : 0 < r / 2 * ‖deriv h 0‖ := mul_pos (by linarith) (norm_pos_iff.mpr hz)
  have w921895 : 0 < ‖deriv h z₁‖ := by
    by_contra hc; push_neg at hc
    have : 2 * t * ‖deriv h z₁‖ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) hc
    linarith
  have w922698 : z₁ ∈ ball z₁ t := mem_ball_self ht
  have w660186 : ∀ u ∈ ball (0:ℂ) t, z₁ + u ∈ ball z₁ t := fun u hu => by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left]; exact mem_ball_zero_iff.mp hu
  have w830699 : ∀ u ∈ ball (0:ℂ) t, HasDerivAt (fun u => h (z₁ + u) - h z₁) (deriv h (z₁ + u)) u :=
    fun u hu => ((w143579 _ (hsub (w660186 u hu))).comp_const_add z₁ u).sub_const _
  have hdisc := w655177 (fun u => h (z₁ + u) - h z₁) t ‖deriv h z₁‖ ht w921895
    (fun u hu => (w830699 u hu).differentiableAt.differentiableWithinAt) (by simp)
    (by rw [(w830699 0 (mem_ball_self ht)).deriv, add_zero])
    (fun u hu => by
      have w495259 := (convex_ball z₁ t).norm_image_sub_le_of_norm_deriv_le
        (fun z hz => hd.differentiableAt (isOpen_ball.mem_nhds (hsub hz))) w700477 w922698 (w660186 u hu)
      rw [add_sub_cancel_left] at w495259
      calc ‖h (z₁ + u) - h z₁‖ ≤ 2 * ‖deriv h z₁‖ * ‖u‖ := w495259
        _ ≤ 2 * ‖deriv h z₁‖ * t :=
          mul_le_mul_of_nonneg_left (mem_ball_zero_iff.mp hu).le (by linarith))
  have w102701 : ball (h z₁) (‖deriv h z₁‖ * t / 40) ⊆ h '' ball 0 r := by
    intro w hw
    obtain ⟨u, hu, hwu⟩ := hdisc (show w - h z₁ ∈ ball (0:ℂ) (‖deriv h z₁‖ * t / 40) by
      rw [mem_ball_zero_iff]; rwa [mem_ball, dist_eq_norm] at hw)
    have w020452 : h (z₁ + u) - h z₁ = w - h z₁ := hwu
    exact ⟨z₁ + u, hsub (w660186 u hu), by linear_combination w020452⟩
  have hc := w940025 g h r _ n (h z₁) hgh w423081 w102701
  have hpi := Real.pi_le_four
  have hn : (0:ℝ) ≤ n := Nat.cast_nonneg n
  nlinarith

end w581521.W
