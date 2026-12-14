import P.M78888

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace w439130.w705092.v776857.w995386
open w772194 (v506607 w142498)

theorem w915805 (hk : w772194.w316825) {φ : ℂ → ℂ} {t : ℂ} {s : ℝ} (hs : 0 < s)
    (hφ : DifferentiableOn ℂ φ (ball t s)) : ‖φ t‖ₑ ^ 2 * volume (ball t s) ≤ ∫⁻ z in ball t s, ‖φ z‖ₑ ^ 2 := by
  have hm := volume_preserving_funUnique (Fin 1) ℂ
  have hb : MeasurableEquiv.funUnique (Fin 1) ℂ ⁻¹' ball t s = ball (fun _ => t) s := by
    ext z
    simp [dist_pi_lt_iff hs, Fin.forall_fin_one]
  have hd : DifferentiableOn ℂ (fun z : v506607 1 => φ (z 0)) (ball (fun _ => t) s) :=
    hφ.comp (differentiable_apply 0).differentiableOn fun z hz => by rwa [← hb] at hz
  have h := ((hk 1 _ isOpen_ball).1 _ hd).2 _ s hs Subset.rfl
  have e : ∀ w : ℂ, ENNReal.ofReal (‖w‖ ^ 2) = ‖w‖ₑ ^ 2 := fun w => by
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  simp only [e] at h
  rw [← hb] at h
  rw [← hm.measure_preimage_equiv (ball t s)]
  exact h.trans_eq (hm.setLIntegral_comp_preimage_emb (MeasurableEquiv.measurableEmbedding _)
    (fun z => ‖φ z‖ₑ ^ 2) (ball t s))

private theorem v509915 {c : ℂ} {S : Set ℂ} (hS : S ∈ 𝓝[≠] c) :
    ∀ᶠ z in 𝓝[≠] c, ball z ‖z - c‖ ⊆ S := by
  obtain ⟨ε, hε, h⟩ := Metric.mem_nhdsWithin_iff.1 hS
  filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds c (half_pos hε))] with z hz w hw
  rw [mem_ball, ← dist_eq_norm] at hw
  rw [mem_ball] at hz
  refine h ⟨mem_ball.2 ((dist_triangle w z c).trans_lt (by linarith)), ?_⟩
  rintro rfl
  exact absurd hw (by rw [dist_comm]; exact lt_irrefl _)

theorem w137989 (hk : w772194.w316825) {φ : ℂ → ℂ} {c : ℂ} {S : Set ℂ}
    (hS : S ∈ 𝓝[≠] c) (hφ : DifferentiableOn ℂ φ S) (hint : ∫⁻ z in S, ‖φ z‖ₑ ^ 2 < ⊤) :
    (fun z => φ z - φ c) =o[𝓝[≠] c] fun z => (z - c)⁻¹ := by
  have hsub : Tendsto (fun z : ℂ => z - c) (𝓝[≠] c) (𝓝 0) := by
    have : Continuous fun z : ℂ => z - c := by fun_prop
    simpa using (this.tendsto c).mono_left nhdsWithin_le_nhds
  have hvol : Tendsto (fun z : ℂ => volume (ball z ‖z - c‖)) (𝓝[≠] c) (𝓝 0) := by
    simp only [Complex.volume_ball, ofReal_norm]
    have h₁ := ENNReal.Tendsto.pow (m := fun z : ℂ => ‖z - c‖ₑ) (n := 2) hsub.enorm
    simpa using ENNReal.Tendsto.mul_const (b := NNReal.pi) h₁ (Or.inr ENNReal.coe_ne_top)
  have hI : Tendsto (fun z : ℂ => ∫⁻ w in ball z ‖z - c‖, ‖φ w‖ₑ ^ 2 ∂volume.restrict S) (𝓝[≠] c) (𝓝 0) :=
    tendsto_setLIntegral_zero hint.ne (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hvol
      (fun _ => zero_le) fun z => Measure.restrict_le_self _)
  have h₁ : Tendsto (fun z : ℂ => ‖φ z * (z - c)‖ₑ ^ 2) (𝓝[≠] c) (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hI (Eventually.of_forall fun _ => zero_le) ?_
    filter_upwards [v509915 hS, self_mem_nhdsWithin] with z hz w100591
    rw [Measure.restrict_restrict_of_subset hz]
    refine le_trans ?_ (w915805 hk (norm_pos_iff.2 (sub_ne_zero.2 w100591)) (hφ.mono hz))
    rw [Complex.volume_ball, ofReal_norm, enorm_mul, mul_pow]
    gcongr
    refine le_mul_of_one_le_right' ?_
    exact_mod_cast (show (1 : ℝ) ≤ Real.pi by linarith [Real.pi_gt_three])
  have h₂ : Tendsto (fun z : ℂ => φ z * (z - c)) (𝓝[≠] c) (𝓝 0) := by
    have h₃ := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h₁
    simp only [Function.comp_def, ENNReal.toReal_pow, toReal_enorm, ENNReal.toReal_zero] at h₃
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simpa only [Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using h₃.sqrt
  refine (Asymptotics.isLittleO_iff_tendsto' ?_).2 ?_
  · filter_upwards [self_mem_nhdsWithin] with z hz h
    exact absurd (inv_eq_zero.1 h) (sub_ne_zero.2 hz)
  · simpa [sub_mul] using h₂.sub (hsub.const_mul (φ c))

theorem v013268 (hk : w772194.w316825) {η φ : ℂ → ℂ} (hη : DifferentiableOn ℂ η (ball 0 2))
    (h₁ : ∀ t ∈ sphere (0 : ℂ) 1, η t ≠ 0) (h₀ : η 0 ≠ 0) (hφ : DifferentiableOn ℂ φ {t ∈ ball (0 : ℂ) 2 | η t ≠ 0})
    (hint : ∫⁻ t in {t ∈ ball (0 : ℂ) 2 | η t ≠ 0}, ‖φ t‖ₑ ^ 2 < ⊤) : Real.circleAverage φ 0 1 = φ 0 := by
  classical
  set ψ : ℂ → ℂ := fun t => if η t = 0 then limUnder (𝓝[≠] t) φ else φ t with hψ
  have hd : DifferentiableOn ℂ ψ (ball 0 2) := by
    intro t ht
    have hS : {t ∈ ball (0 : ℂ) 2 | η t ≠ 0} ∈ 𝓝[≠] t :=
      inter_mem (mem_nhdsWithin_of_mem_nhds (isOpen_ball.mem_nhds ht))
        (w788975 hη (mem_ball_self two_pos) h₀ ht)
    refine DifferentiableAt.differentiableWithinAt ?_
    have hN := insert_mem_nhds_iff.2 hS
    by_cases h : η t = 0
    · refine ((Complex.differentiableOn_update_limUnder_insert_of_isLittleO hS hφ
        (w137989 hk hS hφ hint)).differentiableAt hN).congr_of_eventuallyEq ?_
      filter_upwards [hN] with z hz
      by_cases hzt : z = t
      · simp [hψ, hzt, h]
      · simp [hψ, hzt, (hz.resolve_left hzt).2]
    · rw [insert_eq_of_mem (show t ∈ {t ∈ ball (0 : ℂ) 2 | η t ≠ 0} from ⟨ht, h⟩)] at hN
      refine (hφ.differentiableAt hN).congr_of_eventuallyEq ?_
      filter_upwards [hN] with z hz
      simp [hψ, hz.2]
  have hc : DiffContOnCl ℂ ψ (ball 0 |1|) := by
    refine DifferentiableOn.diffContOnCl (hd.mono ?_)
    rw [abs_one]
    exact closure_ball_subset_closedBall.trans (closedBall_subset_ball one_lt_two)
  calc Real.circleAverage φ 0 1 = Real.circleAverage ψ 0 1 :=
        Real.circleAverage_congr_sphere fun z hz => by simp [hψ, h₁ z (by simpa using hz)]
    _ = ψ 0 := hc.circleAverage
    _ = φ 0 := by simp [hψ, h₀]

end w439130.w705092.v776857.w995386
