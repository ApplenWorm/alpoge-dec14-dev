import P.M61363
import P.M86249

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexOrder

namespace w439130.w772194

variable {N n : ℕ}

namespace w731832

private lemma w086785 : Continuous (w142498 : v506607 N → ℝ) := by
  unfold w142498; fun_prop

private lemma w584610 (v : v506607 N) : 0 ≤ w142498 v := by
  unfold w142498; positivity

private lemma w736067 {v : v506607 N} (w573381 : v ≠ 0) : 0 < w142498 v := by
  unfold w142498
  obtain ⟨i, hi⟩ := Function.ne_iff.mp w573381
  have hi' : 0 < ‖v i‖ ^ 2 := pow_pos (norm_pos_iff.mpr hi) 2
  exact lt_of_lt_of_le hi' (Finset.single_le_sum (f := fun j => ‖v j‖ ^ 2) (fun j _ => by positivity)
    (Finset.mem_univ i))

private lemma w982680 (y : v506607 N) : Continuous (w189011 y) := by
  unfold w189011 w142498 dotProduct; fun_prop

private lemma w945954 {b e c s : ℝ} (he : 0 ≤ e) (w682459 : e ≤ c) (hs : 0 ≤ s) :
    b * e * s ≤ |b| * c * s := by
  apply mul_le_mul_of_nonneg_right _ hs
  exact (mul_le_mul_of_nonneg_right (le_abs_self b) he).trans (mul_le_mul_of_nonneg_left w682459 (abs_nonneg b))

theorem w005362 (hG : w915377) (hF : w527779) (hD : v702385)
    (C : w109341 N n) (δ : ℝ) (φ : v506607 N → ℝ) (hφ : v935088 φ) (x : v506607 N) (ε L : ℝ) (hε : 0 < ε)
    (X : ℕ → ℂ → v506607 N) (hX : ∀ k, C.v732368 x (X k)) (w966046 : ∀ k, X k 0 = x) (w974015 : ∀ k, w075430 (X k) ≤ L)
    (Y : ℂ → v506607 N) (hY : DifferentiableOn ℂ Y (ball 0 1)) (w851706 : ∀ z ∈ ball (0 : ℂ) 1, Y z ∈ C.w715738)
    (hconv : TendstoLocallyUniformlyOn X Y atTop (ball 0 1)) :
    C.v732368 x Y ∧ ∀ θ > 0, ∃ᶠ k in atTop, C.w464261 δ φ ε (X k) ≤ C.w464261 δ φ ε Y + θ := by
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have w660390 : ∀ k, DifferentiableOn ℂ (X k) (ball 0 1) := fun k => (hX k).1.1
  have w167635 : ∀ z ∈ ball (0 : ℂ) 1, Tendsto (fun k => X k z) atTop (𝓝 (Y z)) := fun z hz => hconv.tendsto_at hz
  have hderiv : TendstoLocallyUniformlyOn (deriv ∘ X) (deriv Y) atTop (ball 0 1) :=
    hconv.deriv (Eventually.of_forall w660390) isOpen_ball
  have w686755 : ∀ z ∈ ball (0 : ℂ) 1, Tendsto (fun k => deriv (X k) z) atTop (𝓝 (deriv Y z)) :=
    fun z hz => hderiv.tendsto_at hz
  have w597482 : Y 0 = x := by
    have h := w167635 0 h0
    simp only [w966046] at h
    exact (tendsto_nhds_unique tendsto_const_nhds h).symm
  set f : ℕ → ℂ → ℝ := fun k z => w142498 (deriv (X k) z) / w142498 (X k z) with hf
  set g : ℂ → ℝ := fun z => w142498 (deriv Y z) / w142498 (Y z) with hg
  have hfg : ∀ z ∈ ball (0 : ℂ) 1, Tendsto (fun k => f k z) atTop (𝓝 (g z)) := by
    intro z hz
    exact ((w086785.tendsto _).comp (w686755 z hz)).div ((w086785.tendsto _).comp (w167635 z hz))
      (w736067 (w851706 z hz).1).ne'
  have w001537 : ∀ k z, 0 ≤ f k z := fun k z => div_nonneg (w584610 _) (w584610 _)
  have w189015 : ∀ z, 0 ≤ g z := fun z => div_nonneg (w584610 _) (w584610 _)
  set μ := volume.restrict (ball (0 : ℂ) 1) with hμ
  have hfi : ∀ k, Integrable (f k) μ := fun k => (hX k).2.2
  have hae : ∀ᵐ z ∂μ, z ∈ ball (0 : ℂ) 1 := ae_restrict_mem measurableSet_ball
  have hgm : AEStronglyMeasurable g μ :=
    aestronglyMeasurable_of_tendsto_ae atTop (fun k => (hfi k).aestronglyMeasurable)
      (hae.mono fun z hz => hfg z hz)
  have w980384 : ∀ k, ∫⁻ z, ENNReal.ofReal (f k z) ∂μ = ENNReal.ofReal (w075430 (X k)) := fun k =>
    (ofReal_integral_eq_lintegral_ofReal (hfi k) (Eventually.of_forall (w001537 k))).symm
  have w574495 : ∫⁻ z, ENNReal.ofReal (g z) ∂μ ≤ liminf (fun k => ENNReal.ofReal (w075430 (X k))) atTop := by
    calc ∫⁻ z, ENNReal.ofReal (g z) ∂μ = ∫⁻ z, liminf (fun k => ENNReal.ofReal (f k z)) atTop ∂μ := by
          apply lintegral_congr_ae
          filter_upwards [hae] with z hz
          exact (((ENNReal.continuous_ofReal.tendsto _).comp (hfg z hz)).liminf_eq).symm
      _ ≤ liminf (fun k => ∫⁻ z, ENNReal.ofReal (f k z) ∂μ) atTop :=
          lintegral_liminf_le' (fun k => (hfi k).aemeasurable.ennreal_ofReal)
      _ = liminf (fun k => ENNReal.ofReal (w075430 (X k))) atTop := by simp_rw [w980384]
  have w274835 : liminf (fun k => ENNReal.ofReal (w075430 (X k))) atTop ≤ ENNReal.ofReal L :=
    liminf_le_of_frequently_le' (Frequently.of_forall fun k => ENNReal.ofReal_le_ofReal (w974015 k))
  have hgi : Integrable g μ := by
    refine ⟨hgm, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall w189015)]
    exact (w574495.trans w274835).trans_lt ENNReal.ofReal_lt_top
  have w412194 : C.v732368 x Y := ⟨⟨hY, w851706⟩, ⟨1, by rw [one_smul, w597482]⟩, hgi⟩
  have w676859 : ENNReal.ofReal (w075430 Y) = ∫⁻ z, ENNReal.ofReal (g z) ∂μ :=
    ofReal_integral_eq_lintegral_ofReal hgi (Eventually.of_forall w189015)
  have w508248 : ∀ k, 0 ≤ w075430 (X k) := fun k => integral_nonneg (w001537 k)
  have w578660 : 0 ≤ w075430 Y := integral_nonneg w189015
  have w473980 : ∀ t > 0, ∀ᶠ k in atTop, w075430 Y - t ≤ w075430 (X k) := by
    intro t ht
    by_cases hpos : w075430 Y - t ≤ 0
    · exact Eventually.of_forall fun k => hpos.trans (w508248 k)
    · replace hpos := not_le.mp hpos
      have hlt : ENNReal.ofReal (w075430 Y - t) < liminf (fun k => ENNReal.ofReal (w075430 (X k))) atTop := by
        calc ENNReal.ofReal (w075430 Y - t) < ENNReal.ofReal (w075430 Y) :=
              (ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith)
          _ ≤ _ := w676859 ▸ w574495
      filter_upwards [eventually_lt_of_lt_liminf hlt] with k hk
      exact ((ENNReal.ofReal_lt_ofReal_iff' ).1 hk).1.le
  have w048417 : Tendsto (fun k => w189011 (X k 0) (deriv (X k) 0)) atTop (𝓝 (w189011 (Y 0) (deriv Y 0))) := by
    simp only [w966046, w597482]
    exact ((w982680 x).tendsto _).comp (w686755 0 h0)
  obtain ⟨b, hb⟩ := hD N n C δ φ hφ
  have w032464 : ∀ t > 0, ∀ᶠ k in atTop, C.v867252 δ φ Y ≤ C.v867252 δ φ (X k) + t := by
    intro t ht
    set K := |b| * (|L| + w075430 Y) with hK
    have hK0 : 0 ≤ K := mul_nonneg (abs_nonneg b) (add_nonneg (abs_nonneg L) w578660)
    set s := t / (4 * (K + 1)) with hs
    have hs0 : 0 < s := by positivity
    have hKs : K * s ≤ t / 4 := by
      rw [hs, mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    set r := Real.exp (-s) with hr
    have hr1 : r ∈ Ioo (0 : ℝ) 1 := ⟨Real.exp_pos _, by rw [Real.exp_lt_one_iff]; linarith⟩
    have w418901 : -Real.log r = s := by rw [hr, Real.log_exp, neg_neg]
    have hlim := w819994.w450732 hF C δ φ hφ X Y (fun k => (hX k).1)
      ⟨hY, w851706⟩ hconv r hr1
    have w000881 := hlim.eventually (Ioi_mem_nhds (by linarith : C.v867252 δ φ (fun z => Y (r * z)) - t / 4 <
      C.v867252 δ φ (fun z => Y (r * z))))
    filter_upwards [w000881] with k hk
    have w098717 := abs_le.mp (hb x Y w412194 r hr1).2.2
    have w051119 := abs_le.mp (hb x (X k) (hX k) r hr1).2.2
    rw [w418901] at w098717 w051119
    have h1 : b * w075430 Y * s ≤ |b| * w075430 Y * s := w945954 w578660 le_rfl hs0.le
    have h2 : b * w075430 (X k) * s ≤ |b| * |L| * s := w945954 (w508248 k) ((w974015 k).trans (le_abs_self L)) hs0.le
    have h3 : K * s = |b| * |L| * s + |b| * w075430 Y * s := by rw [hK]; ring
    linarith [w098717.1, w098717.2, w051119.1, w051119.2]
  refine ⟨w412194, fun θ hθ => ?_⟩
  have h1 := w048417.eventually (Iio_mem_nhds (by linarith : w189011 (Y 0) (deriv Y 0) <
    w189011 (Y 0) (deriv Y 0) + θ / 3))
  have h2 := w032464 (θ / 3) (by positivity)
  have h3 := w473980 (θ / (3 * ε)) (by positivity)
  refine Eventually.frequently ?_
  filter_upwards [h1, h2, h3] with k w578897 w053627 w809222
  have h4 : ε * (w075430 Y - θ / (3 * ε)) ≤ ε * w075430 (X k) := mul_le_mul_of_nonneg_left w809222 hε.le
  have h5 : ε * (θ / (3 * ε)) = θ / 3 := by field_simp
  rw [mul_sub, h5] at h4
  unfold w109341.w464261
  linarith

end w731832

end w439130.w772194
