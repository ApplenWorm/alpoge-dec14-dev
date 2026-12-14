import P.M86833
set_option autoImplicit false
noncomputable section
namespace w810138.w527224
open Matrix Complex Filter Topology Metric
open w810138.w468798 (w768082 w541248 sym w074208 w624951 w177209 w990159 w154094 w919917 v996760 w052118 w468274 w925139 v017302 w927159 v645707)
open MvPolynomial (eval)

theorem w220342 : w805170 := by
  intro P ρ hP ⟨h0, h1, h2, h3⟩
  have hρ : 0 < 2 / ρ := by positivity
  have w653026 : 1 ≤ 1 / ρ := by rw [le_div_iff₀ h0]; linarith
  have w337119 : 2 / ρ = 1 / ρ + 1 / ρ := by ring
  let κ : ℂ → ℝ := fun t => (2 / ρ) / max ‖t‖ (2 / ρ)
  let ν : ℂ → ℂ → ℝ := fun p t => max (ρ / (4 * ‖t - p‖) - 1) 0
  have w525533 : ∀ t, ‖t‖ ≤ 2 / ρ → κ t = 1 := fun t ht => by simp only [κ, max_eq_right ht, div_self hρ.ne']
  have w095620 : ∀ p t, ρ / 4 ≤ ‖t - p‖ → ν p t = 0 := fun p t ht => by
    refine max_eq_right (sub_nonpos.2 ((div_le_one (by linarith)).2 (by linarith)))
  refine ⟨fun t => t * κ t + ∑ p ∈ hP.toFinset, (t - p) * ν p t, ?_, ?_, fun t ht => ?_⟩
  · refine ContinuousOn.add (Continuous.continuousOn (continuous_id.mul (continuous_ofReal.comp ?_)))
      (continuousOn_finset_sum _ fun p hp => ContinuousOn.mul (by fun_prop) (continuous_ofReal.comp_continuousOn ?_))
    · exact continuous_const.div (by fun_prop) fun t => (lt_max_of_lt_right hρ).ne'
    · refine ContinuousOn.sup (ContinuousOn.sub (continuousOn_const.div (by fun_prop) fun t ht => ?_)
        continuousOn_const) continuousOn_const
      exact mul_ne_zero (by norm_num) (norm_ne_zero_iff.2 (sub_ne_zero.2 fun e => ht (e ▸ hP.mem_toFinset.1 hp)))
  · simp only [zero_mul, zero_add]
    refine Finset.sum_eq_zero fun p hp => ?_
    rw [w095620 p 0 (by have := (h2 p (hP.mem_toFinset.1 hp)).1; rw [zero_sub, norm_neg]; linarith)]
    simp
  simp only
  by_cases hc : ∀ p ∈ P, ρ / 4 ≤ ‖t - p‖
  · rw [Finset.sum_eq_zero fun p hp => by rw [w095620 p t (hc p (hP.mem_toFinset.1 hp))]; simp, add_zero]
    by_cases h4 : ‖t‖ ≤ 2 / ρ
    · rw [w525533 t h4]
      refine ⟨by simpa using ⟨h4, hc⟩, fun s _ => ?_⟩
      convert ht using 2
      push_cast; ring
    · push Not at h4
      have t0 : 0 < ‖t‖ := hρ.trans h4
      have e1 : ‖t‖ * κ t = 2 / ρ := by simp only [κ, max_eq_left h4.le]; field_simp
      have w450000 : 0 ≤ κ t := by simp only [κ]; positivity
      have e2 : ‖t * κ t‖ = 2 / ρ := by rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg w450000, e1]
      refine ⟨⟨e2.le, fun p hp => ?_⟩, fun s hs hm => ?_⟩
      · have := norm_sub_norm_le (t * κ t) p
        linarith [(h2 p hp).2]
      · have w694113 : ((1 - s : ℝ) : ℂ) * t + s * (t * κ t) = t * ((1 - s + s * κ t : ℝ) : ℂ) := by push_cast; ring
        have := (h2 _ hm).2
        have s1 := sub_nonneg.2 hs.2
        have s0 := hs.1
        rw [w694113, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at this
        have w033666 : ‖t‖ * (1 - s + s * κ t) = (1 - s) * ‖t‖ + s * (2 / ρ) := by rw [← e1]; ring
        nlinarith
  · push Not at hc
    obtain ⟨p, hp, hlt⟩ := hc
    have t0 : 0 < ‖t - p‖ := norm_pos_iff.2 (sub_ne_zero.2 fun e => ht (e ▸ hp))
    have w278090 : ∀ u : ℂ, ‖u - p‖ ≤ ρ / 4 → ‖u‖ ≤ 2 / ρ ∧ ∀ p' ∈ P, p' ≠ p → ρ / 4 ≤ ‖u - p'‖ := by
      intro u hu
      refine ⟨by linarith [norm_sub_norm_le u p, (h2 p hp).2], fun p' hp' w713276 => ?_⟩
      have a1 := h3 p' hp' p hp w713276
      have a2 := norm_sub_le (u - p) (u - p')
      rw [show u - p - (u - p') = p' - p by ring] at a2
      linarith
    rw [w525533 t (w278090 t hlt.le).1, Finset.sum_eq_single_of_mem p (hP.mem_toFinset.2 hp) fun p' hp' w713276 => by
      rw [w095620 p' t ((w278090 t hlt.le).2 p' (hP.mem_toFinset.1 hp') w713276)]; simp]
    have n0 : 0 ≤ ν p t := le_max_right _ _
    have n1 : ‖t - p‖ * (1 + ν p t) = ρ / 4 := by
      have : 0 ≤ ρ / (4 * ‖t - p‖) - 1 := sub_nonneg.2 ((one_le_div (by linarith)).2 (by linarith))
      simp only [ν, max_eq_left this]
      field_simp
      ring
    have nm : ∀ s : ℝ, 0 ≤ s → ‖((1 - s : ℝ) : ℂ) * t + s * (t * (1 : ℝ) + (t - p) * ν p t) - p‖ =
        ‖t - p‖ * (1 + s * ν p t) := by
      intro s hs
      rw [show ((1 - s : ℝ) : ℂ) * t + s * (t * (1 : ℝ) + (t - p) * ν p t) - p =
        (t - p) * ((1 + s * ν p t : ℝ) : ℂ) by push_cast; ring, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]
    have e1 : ‖t * (1 : ℝ) + (t - p) * ν p t - p‖ = ρ / 4 := by
      have := nm 1 zero_le_one
      rw [one_mul, n1] at this
      simpa using this
    refine ⟨⟨(w278090 _ e1.le).1, fun p' hp' => ?_⟩, fun s hs hm => ?_⟩
    · by_cases w713276 : p' = p
      · rw [w713276, e1]
      · exact (w278090 _ e1.le).2 p' hp' w713276
    · have a1 := nm s hs.1
      have s0 := hs.1
      have a2 : ‖t - p‖ * (1 + s * ν p t) ≤ ρ / 4 := by
        rw [← n1]; gcongr; nlinarith [hs.2]
      have a3 : 0 < ‖t - p‖ * (1 + s * ν p t) := by positivity
      have := (w278090 _ (a1.le.trans a2)).2 _ hm fun e => by rw [e, sub_self, norm_zero] at a1; linarith
      rw [sub_self, norm_zero] at this
      linarith

theorem w400397 {Z : Set ℂ} (w512847 : Z.Finite) (h0 : 0 ∉ Z) : ∃ η, w615345 Z η := by
  have lt : ∀ c : ℝ, 0 < c → ∀ᶠ η in 𝓝[>] (0 : ℝ), η ≤ c := fun c hc =>
    mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds hc)
  have : ∀ᶠ η in 𝓝[>] (0 : ℝ), w615345 Z η := by
    refine Eventually.and self_mem_nhdsWithin ((lt 1 one_pos).and (Eventually.and
      ((eventually_all_finite w512847).2 fun p hp => ?_) ((eventually_all_finite w512847).2 fun p _ =>
        (eventually_all_finite w512847).2 fun p' _ => ?_)))
    · have p0 : 0 < ‖p‖ := norm_pos_iff.2 fun e => h0 (e ▸ hp)
      filter_upwards [lt _ p0, lt (1 / ‖p‖) (by positivity), self_mem_nhdsWithin] with η a1 a2 a3
      exact ⟨a1, (le_one_div p0 a3).2 a2⟩
    · by_cases e : p = p'
      · exact Eventually.of_forall fun _ h => absurd e h
      · filter_upwards [lt _ (norm_pos_iff.2 (sub_ne_zero.2 e))] with η a _ using a
  exact this.exists

theorem w707637 : w028416 := by
  intro d _ h b o₁ hb hfin hm
  obtain ⟨η, h0, h1, h2, h3⟩ := w400397 (hfin o₁) (by simpa [w095070] using hb)
  have w000881 : ∀ᶠ o in 𝓝 o₁, ∀ p ∈ w095070 h b o₁, ∃ u ∈ w095070 h b o, ‖u - p‖ ≤ η / 32 := by
    refine (eventually_all_finite (hfin o₁)).2 fun p hp => ?_
    have a1 : ∀ᶠ o in 𝓝 o₁, ∀ t ∈ sphere p (η / 32), ‖eval (b + p • o) h‖ < ‖eval (b + t • o) h‖ := by
      refine (isCompact_sphere _ _).eventually_forall_of_forall_eventually fun t ht => ?_
      have c1 : Continuous fun x : (d → ℂ) × ℂ => ‖eval (b + p • x.1) h‖ :=
        ((MvPolynomial.continuous_eval h).comp (by fun_prop)).norm
      have c2 : Continuous fun x : (d → ℂ) × ℂ => ‖eval (b + x.2 • x.1) h‖ :=
        ((MvPolynomial.continuous_eval h).comp (by fun_prop)).norm
      refine c1.continuousAt.eventually_lt c2.continuousAt ?_
      have hp' : eval (b + p • o₁) h = 0 := hp
      simp only [hp', norm_zero]
      refine norm_pos_iff.2 fun e => ?_
      rw [mem_sphere, dist_eq_norm] at ht
      have := h3 t e p hp fun e' => by rw [e', sub_self, norm_zero] at ht; linarith
      linarith
    filter_upwards [a1] with o ho
    by_contra hc
    push Not at hc
    have w575353 : 0 < η / 32 := by positivity
    have ne : ∀ t ∈ closedBall p (η / 32), (w812946 h b o).eval t ≠ 0 := fun t ht e => by
      rw [w771501] at e
      rw [mem_closedBall, dist_eq_norm] at ht
      exact absurd (hc t e) (not_lt.2 ht)
    have hd : DiffContOnCl ℂ (fun t => ((w812946 h b o).eval t)⁻¹) (ball p (η / 32)) := by
      refine DifferentiableOn.diffContOnCl ?_
      rw [closure_ball _ w575353.ne']
      exact (w812946 h b o).differentiable.differentiableOn.inv ne
    obtain ⟨t, ht, hmax⟩ := Complex.exists_mem_frontier_isMaxOn_norm isBounded_ball (nonempty_ball.2 w575353) hd
    rw [frontier_ball _ w575353.ne'] at ht
    have a2 : ‖((w812946 h b o).eval p)⁻¹‖ ≤ ‖((w812946 h b o).eval t)⁻¹‖ := hmax (subset_closure (mem_ball_self w575353))
    rw [norm_inv, norm_inv, inv_le_inv₀ (norm_pos_iff.2 (ne _ (mem_closedBall_self w575353.le)))
      (norm_pos_iff.2 (ne _ (sphere_subset_closedBall ht))), w771501, w771501] at a2
    exact absurd (ho t ht) (not_lt.2 a2)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 w000881
  have w881442 : ∀ u p u' p' : ℂ, ‖p - p'‖ ≤ ‖u - u'‖ + ‖u - p‖ + ‖u' - p'‖ := fun u p u' p' => by
    have a1 := norm_add_le (u - u' - (u - p)) (u' - p')
    have a2 := norm_sub_le (u - u') (u - p)
    rw [show u - u' - (u - p) + (u' - p') = p - p' by ring] at a1
    linarith
  have key : ∀ o ∈ ball o₁ ε, ∃ φ : ℂ → ℂ, φ '' w095070 h b o₁ = w095070 h b o ∧ ∀ p ∈ w095070 h b o₁, ‖φ p - p‖ ≤ η / 32 := by
    intro o ho
    choose! φ hφ hφ' using hball o ho
    refine ⟨φ, Set.eq_of_subset_of_ncard_le (by rintro _ ⟨p, hp, rfl⟩; exact hφ p hp) ?_ (hfin o), hφ'⟩
    rw [Set.InjOn.ncard_image fun p hp p' hp' e => ?_]
    · exact hm o
    by_contra w713276
    have a1 := w881442 (φ p) p (φ p') p'
    have a2 : ‖φ p - φ p'‖ = 0 := by rw [e, sub_self, norm_zero]
    linarith [h3 p hp p' hp' w713276, hφ' p hp, hφ' p' hp']
  refine ⟨η / 2, ε, hε, fun o ho => ?_⟩
  obtain ⟨φ, e1, hφ⟩ := key o ho
  have hη : 1 ≤ 1 / η := by rw [le_div_iff₀ h0]; linarith
  refine ⟨⟨by positivity, by linarith, ?_, ?_⟩, fun o' ho' t ht w285409 => ?_⟩
  · rw [← e1]
    rintro _ ⟨p, hp, rfl⟩
    have a1 := norm_sub_norm_le (φ p) p
    have a2 := norm_sub_norm_le p (φ p)
    rw [norm_sub_rev] at a2
    rw [show 1 / (η / 2) = 1 / η + 1 / η by field_simp; ring]
    constructor <;> linarith [hφ p hp, (h2 p hp).1, (h2 p hp).2]
  · rw [← e1]
    rintro _ ⟨p, hp, rfl⟩ _ ⟨p', hp', rfl⟩ w713276
    linarith [w881442 (φ p) p (φ p') p', h3 p hp p' hp' fun e => w713276 (congrArg φ e), hφ p hp, hφ p' hp']
  · obtain ⟨φ', e2, hφ'⟩ := key o' ho'
    rw [← e2] at w285409
    obtain ⟨p, hp, rfl⟩ := w285409
    have a1 := ht.2 (φ p) (e1 ▸ ⟨p, hp, rfl⟩)
    have a2 := norm_sub_le (φ' p - p) (φ p - p)
    rw [show φ' p - p - (φ p - p) = φ' p - φ p by ring] at a2
    linarith [hφ p hp, hφ' p hp]

end w810138.w527224
