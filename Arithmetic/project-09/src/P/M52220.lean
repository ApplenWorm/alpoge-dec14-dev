import P.M61363

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff

namespace w439130.w772194.w783815

variable {n : ℕ} {ρ : v506607 n → ℝ}

private lemma w853336 (hρ : w163219 ρ) {ζ : v506607 n} (h : ρ ζ ≠ 0) : ‖ζ‖ < 1 := by
  have := hρ.2.2.1 (subset_tsupport ρ (Function.mem_support.mpr h))
  simpa [mem_ball_zero_iff] using this

private lemma w518348 {y ζ : v506607 n} {s : ℝ} (hs : 0 < s) (hζ : ‖ζ‖ < 1) :
    y + s • ζ ∈ ball y s := by
  rw [mem_ball_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos hs]
  nlinarith [norm_nonneg ζ]

private lemma w507294 (hρ : w163219 ρ) : HasCompactSupport ρ :=
  isCompact_of_isClosed_isBounded (isClosed_tsupport ρ) (isBounded_ball.subset hρ.2.2.1)

private lemma w414106 (hρ : w163219 ρ) : Integrable ρ :=
  hρ.1.continuous.integrable_of_hasCompactSupport (w507294 hρ)

private lemma w898780 {Ω : Set (v506607 n)} {w : v506607 n → ℝ}
    (w976298 : IsOpen Ω) (hw : UpperSemicontinuousOn w Ω) : Measurable (Ω.indicator w) := by
  refine measurable_of_Iio fun c => ?_
  have hopen : IsOpen (Ω ∩ w ⁻¹' Iio c) := by
    refine isOpen_iff_mem_nhds.mpr fun x hx => ?_
    have h := hw x hx.1 c hx.2
    rw [nhdsWithin_eq_nhds.mpr (w976298.mem_nhds hx.1)] at h
    exact Filter.inter_mem (w976298.mem_nhds hx.1) h
  have he : Ω.indicator w ⁻¹' Iio c = (Ω ∩ w ⁻¹' Iio c) ∪ (Ωᶜ ∩ (fun _ => (0 : ℝ)) ⁻¹' Iio c) := by
    ext x
    by_cases hx : x ∈ Ω <;> simp [hx, Set.indicator]
  rw [he]
  exact hopen.measurableSet.union (w976298.measurableSet.compl.inter (measurable_const measurableSet_Iio))


theorem w521966 {n : ℕ} {ρ : v506607 n → ℝ} (hρ : w163219 ρ) {w : v506607 n → ℝ} {b : ℝ} {y : v506607 n}
    {s : ℝ} (hs : 0 < s) (hb : ∀ x ∈ ball y s, |w x| ≤ b) : |w314126 ρ s w y| ≤ b := by
  have h1 : ‖w314126 ρ s w y‖ ≤ ∫ ζ, ρ ζ * b := by
    refine norm_integral_le_of_norm_le ((w414106 hρ).mul_const b) (Eventually.of_forall ?_)
    intro ζ
    by_cases h : ρ ζ = 0
    · simp [h]
    · rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (hρ.2.1 ζ), Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hb _ (w518348 hs (w853336 hρ h))) (hρ.2.1 ζ)
  rw [integral_mul_const, hρ.2.2.2.1, one_mul] at h1
  simpa [Real.norm_eq_abs] using h1

theorem w962147 {n : ℕ} {ρ : v506607 n → ℝ} (hρ : w163219 ρ) {Ω : Set (v506607 n)} {w : v506607 n → ℝ}
    {b : ℝ} (w976298 : IsOpen Ω) (hw : UpperSemicontinuousOn w Ω) (hb : ∀ y ∈ Ω, |w y| ≤ b) {y : v506607 n}
    {s ε : ℝ} (hs : 0 < s) (hε : 0 < ε) (hy : closedBall y (s + ε) ⊆ Ω) :
    w314126 ρ s (w314126 ρ ε w) y = w314126 ρ ε (w314126 ρ s w) y := by
  have hmeas : Measurable (Ω.indicator w) := w898780 w976298 hw
  have hmem : ∀ ζ ζ' : v506607 n, ρ ζ ≠ 0 → ρ ζ' ≠ 0 → y + s • ζ + ε • ζ' ∈ Ω := by
    intro ζ ζ' h h'
    apply hy
    rw [mem_closedBall, dist_eq_norm]
    have e : y + s • ζ + ε • ζ' - y = s • ζ + ε • ζ' := by abel
    rw [e]
    calc ‖s • ζ + ε • ζ'‖ ≤ ‖s • ζ‖ + ‖ε • ζ'‖ := norm_add_le _ _
      _ ≤ s + ε := by
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hs, abs_of_pos hε]
        nlinarith [w853336 hρ h, w853336 hρ h', norm_nonneg ζ, norm_nonneg ζ']
  let G : v506607 n → v506607 n → ℝ := fun ζ ζ' => ρ ζ * (ρ ζ' * w (y + s • ζ + ε • ζ'))
  have hG : ∀ ζ ζ', G ζ ζ' = ρ ζ * (ρ ζ' * Ω.indicator w (y + s • ζ + ε • ζ')) := by
    intro ζ ζ'
    by_cases h : ρ ζ = 0
    · simp [G, h]
    by_cases h' : ρ ζ' = 0
    · simp [G, h']
    simp [G, Set.indicator_of_mem (hmem ζ ζ' h h')]
  have hint : Integrable (Function.uncurry G) (volume.prod volume) := by
    have w550054 := w414106 hρ
    have hc : Measurable ρ := hρ.1.continuous.measurable
    refine Integrable.mono' ((w550054.mul_prod w550054).mul_const b) ?_ (Eventually.of_forall ?_)
    · have he : Function.uncurry G = fun p : v506607 n × v506607 n => ρ p.1 * (ρ p.2 * Ω.indicator w (y + s • p.1 + ε • p.2)) := by
        funext p
        exact hG p.1 p.2
      rw [he]
      have hcomp : Measurable (fun p : v506607 n × v506607 n => y + s • p.1 + ε • p.2) :=
        (by fun_prop : Continuous (fun p : v506607 n × v506607 n => y + s • p.1 + ε • p.2)).measurable
      exact ((hc.comp measurable_fst).mul ((hc.comp measurable_snd).mul (hmeas.comp hcomp))).aestronglyMeasurable
    · rintro ⟨ζ, ζ'⟩
      simp only [Function.uncurry_apply_pair, G]
      by_cases h : ρ ζ = 0
      · simp [h]
      by_cases h' : ρ ζ' = 0
      · simp [h']
      rw [norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hρ.2.1 ζ),
        abs_of_nonneg (hρ.2.1 ζ'), Real.norm_eq_abs]
      have hwb := hb _ (hmem ζ ζ' h h')
      have h1 := hρ.2.1 ζ
      have h2 := hρ.2.1 ζ'
      calc ρ ζ * (ρ ζ' * |w (y + s • ζ + ε • ζ')|) ≤ ρ ζ * (ρ ζ' * b) := by gcongr
        _ = ρ ζ * ρ ζ' * b := by ring
  have hL : w314126 ρ s (w314126 ρ ε w) y = ∫ ζ, ∫ ζ', G ζ ζ' := by
    simp only [w314126, G]
    congr 1
    funext ζ
    exact (integral_const_mul _ _).symm
  have hR : w314126 ρ ε (w314126 ρ s w) y = ∫ ζ', ∫ ζ, G ζ ζ' := by
    simp only [w314126, G]
    congr 1
    funext ζ'
    rw [← integral_const_mul]
    congr 1
    funext ζ
    rw [add_right_comm y (ε • ζ')]
    ring
  rw [hL, hR, integral_integral_swap hint]

theorem w599577 {n : ℕ} {ρ : v506607 n → ℝ} (hρ : w163219 ρ) {f : v506607 n → ℝ}
    {z : v506607 n} {δ : ℝ} (hδ : 0 < δ) (hf : ContinuousOn f (ball z δ)) :
    Tendsto (fun ε => w314126 ρ ε f z) (𝓝[>] 0) (𝓝 (f z)) := by
  have hcont : ContinuousAt f z := hf.continuousAt (isOpen_ball.mem_nhds (mem_ball_self hδ))
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro η hη
  obtain ⟨δ₁, hδ₁, h₁⟩ := Metric.continuousAt_iff.mp hcont (η / 2) (half_pos hη)
  refine ⟨min δ δ₁, lt_min hδ hδ₁, fun ε hε w998105 => ?_⟩
  have hε0 : 0 < ε := hε
  have w846788 : ε < min δ δ₁ := by simpa [Real.dist_eq, abs_of_pos hε0] using w998105
  have hint : Integrable (fun ζ => ρ ζ * f (z + ε • ζ)) := by
    refine Continuous.integrable_of_hasCompactSupport ?_ (w507294 hρ).mul_right
    refine continuous_iff_continuousAt.mpr fun w183258 => ?_
    by_cases hζ : w183258 ∈ tsupport ρ
    · have hb : ‖w183258‖ < 1 := by simpa [mem_ball_zero_iff] using hρ.2.2.1 hζ
      have hz : z + ε • w183258 ∈ ball z δ :=
        ball_subset_ball (le_of_lt   (lt_of_lt_of_le w846788 (min_le_left _ _))) (w518348 hε0 hb)
      exact hρ.1.continuous.continuousAt.mul
        ((hf.continuousAt (isOpen_ball.mem_nhds hz)).comp (f := fun ζ => z + ε • ζ) (x := w183258)
          (by fun_prop))
    · have h0 : ρ =ᶠ[𝓝 w183258] 0 := notMem_tsupport_iff_eventuallyEq.mp hζ
      refine (continuousAt_const (y := (0 : ℝ))).congr (h0.mono fun x hx => ?_)
      simp only [Pi.zero_apply] at hx
      simp [hx]
  have heq : w314126 ρ ε f z - f z = ∫ ζ, (ρ ζ * f (z + ε • ζ) - ρ ζ * f z) := by
    rw [integral_sub hint ((w414106 hρ).mul_const _), integral_mul_const, hρ.2.2.2.1, one_mul]
    rfl
  have hle : ‖∫ ζ, (ρ ζ * f (z + ε • ζ) - ρ ζ * f z)‖ ≤ ∫ ζ, ρ ζ * (η / 2) := by
    refine norm_integral_le_of_norm_le ((w414106 hρ).mul_const _) (Eventually.of_forall ?_)
    intro ζ
    by_cases h : ρ ζ = 0
    · simp [h]
    · rw [← mul_sub, norm_mul, Real.norm_eq_abs, abs_of_nonneg (hρ.2.1 ζ)]
      refine mul_le_mul_of_nonneg_left ?_ (hρ.2.1 ζ)
      have hm := w518348 (y := z) hε0 (w853336 hρ h)
      have hd : dist (z + ε • ζ) z < δ₁ :=
        lt_of_lt_of_le (mem_ball.mp hm) (le_of_lt (lt_of_lt_of_le w846788 (min_le_right _ _)))
      exact le_of_lt (by simpa [Real.dist_eq] using h₁ hd)
  rw [integral_mul_const, hρ.2.2.2.1, one_mul] at hle
  rw [Real.dist_eq, heq]
  exact lt_of_le_of_lt hle (half_lt_self hη)

end w439130.w772194.w783815
