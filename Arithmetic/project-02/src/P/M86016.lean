import P.M40020

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex

namespace w439130.w705092.Order

private lemma w513063 {w : ℂ → ℝ} {s : Set ℂ} (hw : ContDiffOn ℝ 2 w s) (hs : IsOpen s) :
    ContinuousOn (w183201 w) s := by
  have h1 : ContDiffOn ℝ 1 (fderiv ℝ w) s := hw.fderiv_of_isOpen hs (by norm_num)
  have h2 : ContinuousOn (fderiv ℝ (fderiv ℝ w)) s := h1.continuousOn_fderiv_of_isOpen hs le_rfl
  exact ((h2.clm_apply continuousOn_const).clm_apply continuousOn_const).add
    ((h2.clm_apply continuousOn_const).clm_apply continuousOn_const)

private lemma w843111 (g : ℂ → ℝ) (β : Option ℂ) (r : ℝ) :
    0 ≤ w149455 (fun t v => √(g t) * ‖v‖) β r :=
  intervalIntegral.integral_nonneg (by positivity) fun _ _ => by positivity

private lemma w766257 (S : Finset ℂ) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧ ∀ b ∈ S, ∀ b' ∈ S, b' ≠ b → 2 * η < ‖b' - b‖ := by
  have h : ∀ᶠ r in 𝓝 (0 : ℝ), r ≤ 1 ∧ ∀ b ∈ S, ∀ b' ∈ S, b' ≠ b → 2 * r < ‖b' - b‖ := by
    refine Eventually.and (Iic_mem_nhds one_pos : ∀ᶠ r in 𝓝 (0 : ℝ), r ≤ 1) ?_
    rw [Filter.eventually_all_finset]
    intro b _
    rw [Filter.eventually_all_finset]
    intro b' _
    by_cases hb : b' = b
    · exact Eventually.of_forall fun _ h => absurd hb h
    · have hd : 0 < ‖b' - b‖ := norm_pos_iff.2 (sub_ne_zero.2 hb)
      filter_upwards [Iio_mem_nhds (half_pos hd)] with r hr _
      have hr' : r < ‖b' - b‖ / 2 := hr
      linarith
  have h' : ∀ᶠ r in 𝓝[>] (0 : ℝ), r ≤ 1 ∧ ∀ b ∈ S, ∀ b' ∈ S, b' ≠ b → 2 * r < ‖b' - b‖ :=
    nhdsWithin_le_nhds h
  obtain ⟨η, ⟨h1, h2⟩, h3⟩ := (h'.and self_mem_nhdsWithin).exists
  exact ⟨η, h3, h1, h2⟩

theorem w113601 : w510652 := by
  intro w713519 w791115 w742125 S w a m δ K hw ha w710622 hm
  have hSo : IsOpen ((↑S : Set ℂ)ᶜ) := S.finite_toSet.isClosed.isOpen_compl
  obtain ⟨hint, w749115⟩ := w791115 S w δ hw
  have w915532 : ∀ t ∉ S, 0 ≤ w183201 w t := hw.2.1
  have hcont : ContinuousOn (w183201 w) (↑S)ᶜ := w513063 hw.1 hSo
  obtain ⟨η, hη, w387727, hsep⟩ := w766257 S
  have hR : 0 < ∑ b ∈ S, ‖b‖ + 2 := by positivity
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hc : 0 < (S.insertNone.card : ℝ) * |K| + 1 := by positivity
  obtain ⟨ε', hε', w360203⟩ : ∃ ε', 0 < ε' ∧ ((S.insertNone.card : ℝ) * |K| + 1) * ε' = ε :=
    ⟨ε / ((S.insertNone.card : ℝ) * |K| + 1), div_pos hε hc, mul_div_cancel₀ ε hc.ne'⟩
  let ρ : Option ℂ → ℝ := fun β => β.elim (∑ b ∈ S, ‖b‖ + 2)⁻¹ fun _ => η
  have hρ : ∀ β, 0 < ρ β := fun β => by cases β <;> simp [ρ, hη, hR]
  have w779278 : ∀ β, ∃ r, 0 < r ∧ r < ρ β ∧ w149455 (fun t v => √(w183201 w t) * ‖v‖) β r ≤ ε' ∧
      (β ∈ S.insertNone →
        |w149455 (fun t => a t) β r - m β| ≤ K * w149455 (fun t v => √(w183201 w t) * ‖v‖) β r) := by
    intro β
    have w000881 : ∀ᶠ r in 𝓝[>] (0 : ℝ), (0 < r ∧ r < ρ β) ∧ (β ∈ S.insertNone →
        |w149455 (fun t => a t) β r - m β| ≤ K * w149455 (fun t v => √(w183201 w t) * ‖v‖) β r) := by
      refine Eventually.and (Ioo_mem_nhdsGT (hρ β)) ?_
      by_cases hβ : β ∈ S.insertNone
      · exact (hm β hβ).mono fun _ h _ => h
      · exact Eventually.of_forall fun _ h => absurd h hβ
    obtain ⟨r, ⟨⟨h0, h1⟩, h3⟩, h2⟩ :=
      (w000881.and_frequently (w742125 S (w183201 w) β ε' hcont w915532 hint hε')).exists
    exact ⟨r, h0, h1, h2, h3⟩
  choose r hr0 w667763 w023502 hrm using w779278
  have w969259 : ∀ b ∈ S, ‖b‖ + r (some b) < (r none)⁻¹ ∧
      ∀ b' ∈ S, b' ≠ b → r (some b) + r (some b') < ‖b' - b‖ := by
    intro b hb
    have w877478 : r (some b) < η := w667763 (some b)
    refine ⟨?_, fun b' hb' w713276 => ?_⟩
    · have hn : r none < (∑ b ∈ S, ‖b‖ + 2)⁻¹ := w667763 none
      have hn' : ∑ b ∈ S, ‖b‖ + 2 < (r none)⁻¹ := (lt_inv_comm₀ (hr0 none) hR).1 hn
      have hb' : ‖b‖ ≤ ∑ b ∈ S, ‖b‖ := Finset.single_le_sum (f := fun x => ‖x‖) (fun _ _ => norm_nonneg _) hb
      linarith
    · have w816850 : r (some b') < η := w667763 (some b')
      have := hsep b hb b' hb' w713276
      linarith
  obtain ⟨w782085, w448553⟩ := w713519 S a r ha hr0 w969259
  have hUS : ball (0 : ℂ) (r none)⁻¹ \ ⋃ b ∈ S, ball b (r b) ⊆ (↑S)ᶜ := fun t ht w082701 =>
    ht.2 (mem_iUnion₂.2 ⟨t, w082701, mem_ball_self (hr0 _)⟩)
  have w262958 : MeasurableSet (ball (0 : ℂ) (r none)⁻¹ \ ⋃ b ∈ S, ball b (r b)) :=
    measurableSet_ball.diff (Finset.measurableSet_biUnion S fun _ _ => measurableSet_ball)
  have hsum : |∑ β ∈ S.insertNone, w149455 (fun t => a t) β (r β)| ≤ 2 * δ := by
    have h1 : |∫ t in ball (0 : ℂ) (r none)⁻¹ \ ⋃ b ∈ S, ball b (r b), w846926 a t| ≤
        ∫ t in ball (0 : ℂ) (r none)⁻¹ \ ⋃ b ∈ S, ball b (r b), |w846926 a t| := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (w846926 a)
    have h2 : ∫ t in ball (0 : ℂ) (r none)⁻¹ \ ⋃ b ∈ S, ball b (r b), 2 * Real.pi * |w846926 a t| ≤
        ∫ t in ball (0 : ℂ) (r none)⁻¹ \ ⋃ b ∈ S, ball b (r b), w183201 w t :=
      setIntegral_mono_on (w782085.abs.const_mul _) (hint.mono_set hUS) w262958
        fun t ht => w710622 t (hUS ht)
    have h3 : ∫ t in ball (0 : ℂ) (r none)⁻¹ \ ⋃ b ∈ S, ball b (r b), w183201 w t ≤
        ∫ t in (↑S)ᶜ, w183201 w t :=
      setIntegral_mono_set hint ((ae_restrict_iff' hSo.measurableSet).2
        (Eventually.of_forall w915532)) hUS.eventuallyLE
    rw [integral_const_mul] at h2
    rw [w448553, abs_neg] at h1
    have hpi := Real.pi_pos
    nlinarith
  have w220495 : ∀ β ∈ S.insertNone, |m β - w149455 (fun t => a t) β (r β)| ≤ |K| * ε' := by
    intro β hβ
    have h0 := w843111 (w183201 w) β (r β)
    rw [abs_sub_comm]
    calc _ ≤ K * w149455 (fun t v => √(w183201 w t) * ‖v‖) β (r β) := hrm β hβ
      _ ≤ |K| * w149455 (fun t v => √(w183201 w t) * ‖v‖) β (r β) :=
        mul_le_mul_of_nonneg_right (le_abs_self K) h0
      _ ≤ |K| * ε' := mul_le_mul_of_nonneg_left (w023502 β) (abs_nonneg K)
  have hdiff : |∑ β ∈ S.insertNone, m β - ∑ β ∈ S.insertNone, w149455 (fun t => a t) β (r β)| ≤
      S.insertNone.card * (|K| * ε') := by
    rw [← Finset.sum_sub_distrib]
    calc _ ≤ ∑ β ∈ S.insertNone, |m β - w149455 (fun t => a t) β (r β)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _β ∈ S.insertNone, |K| * ε' := Finset.sum_le_sum w220495
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  have hsub := abs_sub_abs_le_abs_sub (∑ β ∈ S.insertNone, m β)
    (∑ β ∈ S.insertNone, w149455 (fun t => a t) β (r β))
  have w763817 : 0 ≤ |K| * ε' := by positivity
  nlinarith

end w439130.w705092.Order
