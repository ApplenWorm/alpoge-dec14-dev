import P.M98322
import P.M42171

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex

namespace w439130.w772194.v795747

variable {N n : ℕ}

private lemma w970712 (v : v506607 N) : ‖v‖ ^ 2 ≤ w142498 v := by
  have h0 : 0 ≤ w142498 v := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have w573381 : ‖v‖ ≤ Real.sqrt (w142498 v) := (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i =>
    Real.le_sqrt_of_sq_le (Finset.single_le_sum (f := fun i => ‖v i‖ ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ i))
  calc ‖v‖ ^ 2 ≤ Real.sqrt (w142498 v) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) w573381 2
    _ = w142498 v := Real.sq_sqrt h0

private lemma w975710 (v : v506607 N) : w142498 v ≤ N * ‖v‖ ^ 2 := by
  calc w142498 v ≤ ∑ _i : Fin N, ‖v‖ ^ 2 :=
        Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm v i) 2
    _ = N * ‖v‖ ^ 2 := by simp

private lemma w584610 (v : v506607 N) : 0 ≤ w142498 v := Finset.sum_nonneg fun _ _ => sq_nonneg _

private lemma w124187 (c : ℂ) (v : v506607 N) : w142498 (c • v) = ‖c‖ ^ 2 * w142498 v := by
  simp only [w142498, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, Finset.mul_sum]

private lemma w211992 (y V : v506607 N) (c : ℂ) : w189011 y (c • V) = ‖c‖ ^ 2 * w189011 y V := by
  simp only [w189011, w124187, dotProduct_smul, smul_eq_mul, norm_mul, mul_pow]
  ring

private lemma w603411 (hD : v702385) {C : w109341 N n} {δ : ℝ}
    {φ : v506607 N → ℝ} {x : v506607 N} {ε : ℝ} {X : ℂ → v506607 N} (hφ : v935088 φ) (hε : 0 < ε)
    (hX : C.v503759 δ φ ε x X) :
    ∃ K, 0 ≤ K ∧ ∀ r : ℝ, 1 / 2 ≤ r → r < 1 →
      w075430 X - ∫ z in ball (0 : ℂ) r, w142498 (deriv X z) / w142498 (X z) ≤ K * (1 - r) := by
  obtain ⟨b, hb⟩ := hD N n C δ φ hφ
  set f := w189011 (X 0) (deriv X 0) with hf
  refine ⟨2 * (|f| + |b * w075430 X|) / ε, by positivity, fun r hr1 w367731 => ?_⟩
  have hr0 : 0 < r := by linarith
  obtain ⟨hadm, w841737, hch⟩ := hb x X hX.1 r ⟨hr0, w367731⟩
  have hg := hX.2 _ hadm
  have w311473 : DifferentiableAt ℂ X 0 :=
    hX.1.1.1.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self one_pos))
  have w197245 : deriv (fun z => X (r * z)) 0 = (r : ℂ) • deriv X 0 := by
    have hh : HasDerivAt (fun z : ℂ => (r : ℂ) * z) (r : ℂ) 0 := by
      simpa using (hasDerivAt_id (0 : ℂ)).const_mul (r : ℂ)
    have w966046 : HasDerivAt X (deriv X 0) ((fun z : ℂ => (r : ℂ) * z) 0) := by
      simpa using w311473.hasDerivAt
    exact (w966046.scomp (0 : ℂ) hh).deriv
  simp only [w109341.w464261, mul_zero, w197245, w211992, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    w841737] at hg
  rw [← hf] at hg
  have w823810 : 0 ≤ -Real.log r := neg_nonneg.2 (Real.log_nonpos hr0.le w367731.le)
  have w463900 : -Real.log r ≤ 2 * (1 - r) := by
    have h1 := Real.one_sub_inv_le_log_of_pos hr0
    have h2 : r⁻¹ * r = 1 := inv_mul_cancel₀ hr0.ne'
    have h3 : 0 < r⁻¹ := inv_pos.2 hr0
    nlinarith
  have h1 : (1 - r ^ 2) * f ≤ (1 - r ^ 2) * |f| :=
    mul_le_mul_of_nonneg_left (le_abs_self f) (by nlinarith)
  have h2 : (1 - r ^ 2) * |f| ≤ 2 * (1 - r) * |f| :=
    mul_le_mul_of_nonneg_right (by nlinarith) (abs_nonneg f)
  have h3 : C.v867252 δ φ (fun z => X (r * z)) - C.v867252 δ φ X ≤ b * w075430 X * (-Real.log r) := by
    have := neg_abs_le (C.v867252 δ φ X - C.v867252 δ φ fun z => X (r * z))
    linarith
  have h4 : b * w075430 X * (-Real.log r) ≤ |b * w075430 X| * (2 * (1 - r)) :=
    mul_le_mul (le_abs_self _) w463900 w823810 (abs_nonneg _)
  rw [div_mul_eq_mul_div, le_div_iff₀ hε]
  nlinarith

private lemma w088015 (hE : w296773) (hD : v702385) {C : w109341 N n} {δ : ℝ}
    {φ : v506607 N → ℝ} {x : v506607 N} {ε : ℝ} {X : ℂ → v506607 N} (hφ : v935088 φ) (hε : 0 < ε)
    (hX : C.v503759 δ φ ε x X) :
    ∃ M, ∀ z ∈ ball (0 : ℂ) 1, ‖deriv X z‖ ^ 2 * (1 - ‖z‖) ≤ M * ‖X z‖ ^ 2 := by
  obtain ⟨K, hK0, hK⟩ := w603411 hD hφ hε hX
  set e : ℂ → ℝ := fun z => w142498 (deriv X z) / w142498 (X z) with he
  have w730890 : w075430 X = ∫ z in ball (0 : ℂ) 1, e z := rfl
  have hd : DifferentiableOn ℂ X (ball 0 1) := hX.1.1.1
  have w713276 : ∀ z ∈ ball (0 : ℂ) 1, X z ≠ 0 := fun z hz => (hX.1.1.2 z hz).1.1
  have hint : IntegrableOn e (ball 0 1) := hX.1.2.2
  have he0 : ∀ z, 0 ≤ e z := fun z => div_nonneg (w584610 _) (w584610 _)
  obtain ⟨b', hb'⟩ := hE N (w075430 X)
  have w629422 : ∀ a : ℂ, 2 / 3 ≤ ‖a‖ → ‖a‖ < 1 → e a * (1 - ‖a‖) ≤ 6 * |b'| * K := by
    intro a w350689 w158765
    set s := (1 - ‖a‖) / 2 with w333378
    set r := (3 * ‖a‖ - 1) / 2 with w125413
    have hs : 0 < s := by linarith
    have hsub : ball a s ⊆ ball 0 1 := by
      intro z hz
      rw [mem_ball, dist_eq_norm] at hz
      rw [mem_ball_zero_iff]
      have h := norm_sub_norm_le z a
      linarith
    have w804401 : ball (0 : ℂ) r ⊆ ball 0 1 := ball_subset_ball (by linarith)
    have hdisj : Disjoint (ball a s) (ball (0 : ℂ) r) := by
      rw [Set.disjoint_left]
      intro z hz hz'
      rw [mem_ball, dist_eq_norm] at hz
      rw [mem_ball_zero_iff] at hz'
      have h := norm_sub_norm_le a z
      rw [norm_sub_rev] at h
      linarith
    have hI : ∫ z in ball a s, e z ≤ w075430 X - ∫ z in ball (0 : ℂ) r, e z := by
      have hu := setIntegral_union hdisj measurableSet_ball (hint.mono_set hsub) (hint.mono_set w804401)
      have hm : ∫ z in ball a s ∪ ball 0 r, e z ≤ ∫ z in ball (0 : ℂ) 1, e z :=
        setIntegral_mono_set hint (Eventually.of_forall fun z => he0 z)
          (union_subset hsub w804401).eventuallyLE
      rw [w730890]
      linarith
    have hIE : ∫ z in ball a s, e z ≤ w075430 X := by
      rw [w730890]
      exact setIntegral_mono_set hint (Eventually.of_forall fun z => he0 z) hsub.eventuallyLE
    have w374189 := hb' X a s hs (hd.mono hsub) (fun z hz => w713276 z (hsub hz)) (hint.mono_set hsub) hIE
    have hT := hK r (by linarith) (by linarith)
    have hI0 : 0 ≤ ∫ z in ball a s, e z := setIntegral_nonneg measurableSet_ball fun z _ => he0 z
    have h5 : b' * ∫ z in ball a s, e z ≤ |b'| * ∫ z in ball a s, e z :=
      mul_le_mul_of_nonneg_right (le_abs_self b') hI0
    have w911673 : |b'| * ∫ z in ball a s, e z ≤ |b'| * (K * (1 - r)) :=
      mul_le_mul_of_nonneg_left (hI.trans hT) (abs_nonneg _)
    have h7 : s * (s * e a) ≤ s * (3 * |b'| * K) := by
      have w376869 : 1 - r = 3 * s := by linarith
      rw [w376869] at w911673
      linarith
    have w004267 := le_of_mul_le_mul_left h7 hs
    have w754179 : e a * (1 - ‖a‖) = 2 * (s * e a) := by rw [w333378]; ring
    linarith
  have w359596 : IsCompact (closedBall (0 : ℂ) (2 / 3)) := isCompact_closedBall _ _
  have w604305 : closedBall (0 : ℂ) (2 / 3) ⊆ ball 0 1 := closedBall_subset_ball (by norm_num)
  have hdc : ContinuousOn (deriv X) (ball 0 1) := (hd.analyticOnNhd isOpen_ball).deriv.continuousOn
  obtain ⟨D, hD⟩ := w359596.exists_bound_of_continuousOn (hdc.mono w604305)
  obtain ⟨z0, w333658, w159613⟩ := w359596.exists_isMinOn (nonempty_closedBall.2 (by norm_num))
    (continuous_norm.comp_continuousOn (hd.continuousOn.mono w604305))
  have hm : 0 < ‖X z0‖ := norm_pos_iff.2 (w713276 z0 (w604305 w333658))
  refine ⟨max (6 * |b'| * K * N) (D ^ 2 / ‖X z0‖ ^ 2), fun a ha => ?_⟩
  have ha' : ‖a‖ < 1 := mem_ball_zero_iff.1 ha
  by_cases w350689 : 2 / 3 ≤ ‖a‖
  · have h1 := w629422 a w350689 ha'
    have hpos : 0 < w142498 (X a) :=
      lt_of_lt_of_le (by have := norm_pos_iff.2 (w713276 a ha); positivity) (w970712 _)
    have hq : w142498 (deriv X a) = e a * w142498 (X a) := (div_mul_cancel₀ _ hpos.ne').symm
    calc ‖deriv X a‖ ^ 2 * (1 - ‖a‖) ≤ w142498 (deriv X a) * (1 - ‖a‖) :=
          mul_le_mul_of_nonneg_right (w970712 _) (by linarith)
      _ = (e a * (1 - ‖a‖)) * w142498 (X a) := by rw [hq]; ring
      _ ≤ (6 * |b'| * K) * (N * ‖X a‖ ^ 2) :=
          mul_le_mul h1 (w975710 _) hpos.le (by positivity)
      _ = (6 * |b'| * K * N) * ‖X a‖ ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)
  · have w943180 : a ∈ closedBall (0 : ℂ) (2 / 3) := mem_closedBall_zero_iff.2 (by linarith)
    have w838079 := hD a w943180
    have w960052 : ‖X z0‖ ≤ ‖X a‖ := isMinOn_iff.1 w159613 a w943180
    calc ‖deriv X a‖ ^ 2 * (1 - ‖a‖) ≤ D ^ 2 * 1 :=
          mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) w838079 2) (by linarith [norm_nonneg a]) (by linarith)
            (sq_nonneg _)
      _ = D ^ 2 / ‖X z0‖ ^ 2 * ‖X z0‖ ^ 2 := by rw [mul_one, div_mul_cancel₀ _ (pow_ne_zero 2 hm.ne')]
      _ ≤ D ^ 2 / ‖X z0‖ ^ 2 * ‖X a‖ ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hm.le w960052 2) (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)

theorem w119002 : w301770 := by
  intro _ hE hD N n C δ φ x ε X hφ hε hX
  obtain ⟨M, hM⟩ := w088015 hE hD hφ hε hX
  have hS : IsClosed {y : v506607 N | ∀ j, MvPolynomial.eval y (C.eqn j) = 0} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun j => isClosed_eq (MvPolynomial.continuous_eval _) continuous_const
  have hd : DifferentiableOn ℂ X (ball 0 1) := hX.1.1.1
  obtain ⟨Y, w776505, hYX, w052208, B, hB⟩ := w439130.w772194.w306922.w219280 hS hd
    (fun z hz => (hX.1.1.2 z hz).1.2) (hX.1.1.2 0 (mem_ball_self one_pos)).1.1 hM
  have w948063 : DifferentiableOn ℂ Y (ball 0 1) := hd.congr fun z hz => hYX hz
  refine ⟨Y, ⟨w776505, w948063, ?_⟩, hYX, fun z hz => ⟨(w052208 z hz).2, (w052208 z hz).1⟩⟩
  have w197245 : EqOn (deriv Y) (deriv X) (ball 0 1) := fun z hz =>
    (Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz) hYX).deriv_eq
  refine (hX.1.2.2.const_mul ((N : ℝ) * B ^ 2)).mono'
    (((w948063.analyticOnNhd isOpen_ball).deriv.continuousOn.norm.pow 2).aestronglyMeasurable measurableSet_ball)
    ((ae_restrict_mem measurableSet_ball).mono fun z hz => ?_)
  have w861617 : X z ≠ 0 := (hX.1.1.2 z hz).1.1
  have hpos : 0 < w142498 (X z) := lt_of_lt_of_le (by positivity) (w970712 (X z))
  have hXB : ‖X z‖ ≤ B := hYX hz ▸ hB z (ball_subset_closedBall hz)
  rw [w197245 hz, Real.norm_of_nonneg (sq_nonneg _)]
  calc ‖deriv X z‖ ^ 2 ≤ w142498 (deriv X z) := w970712 _
    _ = w142498 (deriv X z) / w142498 (X z) * w142498 (X z) := by field_simp
    _ ≤ w142498 (deriv X z) / w142498 (X z) * (N * B ^ 2) :=
        mul_le_mul_of_nonneg_left ((w975710 _).trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (norm_nonneg _) hXB 2) (Nat.cast_nonneg _)))
          (div_nonneg (w584610 _) hpos.le)
    _ = N * B ^ 2 * (w142498 (deriv X z) / w142498 (X z)) := mul_comm _ _

end w439130.w772194.v795747
