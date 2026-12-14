import P.M11240

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff

namespace w439130.w772194.w440607

private theorem w665249 {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {ψ : E → ℝ}
    (hψ : ContDiff ℝ 2 ψ) (y : E) {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ > 0, ∀ u : E, ‖u‖ ≤ ρ → ψ (y + u) ≤ ψ y + fderiv ℝ ψ y u +
      fderiv ℝ (fderiv ℝ ψ) y u u / 2 + ε * ‖u‖ ^ 2 / 2 := by
  set B := fderiv ℝ (fderiv ℝ ψ) y
  have h1 : ContDiff ℝ 1 (fderiv ℝ ψ) := hψ.fderiv_right (by norm_num)
  have hdiff : Differentiable ℝ (fderiv ℝ ψ) := h1.differentiable (by norm_num)
  have hcont : Continuous (fderiv ℝ (fderiv ℝ ψ)) := h1.continuous_fderiv (by norm_num)
  have w572745 : Differentiable ℝ ψ := hψ.differentiable (by norm_num)
  obtain ⟨δ, hδ, w887109⟩ := Metric.continuousAt_iff.1 (hcont.continuousAt (x := y)) ε hε
  refine ⟨δ / 2, by positivity, fun u hu => ?_⟩
  set G : E → E →L[ℝ] ℝ := fun z => fderiv ℝ ψ z - B (z - y)
  have hG : ∀ z ∈ closedBall y (δ / 2), HasFDerivWithinAt G (fderiv ℝ (fderiv ℝ ψ) z - B)
      (closedBall y (δ / 2)) z := by
    intro z _
    have h2 : HasFDerivAt (fun z => B (z - y)) B z := by
      exact (B.hasFDerivAt.comp z ((hasFDerivAt_id z).sub_const y)).congr_fderiv (by ext; simp)
    exact ((hdiff z).hasFDerivAt.sub h2).hasFDerivWithinAt
  have w075897 : ∀ z ∈ closedBall y (δ / 2), ‖fderiv ℝ (fderiv ℝ ψ) z - B‖ ≤ ε := by
    intro z hz
    have : dist z y < δ := lt_of_le_of_lt (mem_closedBall.1 hz) (by linarith)
    exact le_of_lt (by simpa [dist_eq_norm] using w887109 this)
  set c := B u u + ε * ‖u‖ ^ 2
  set h : ℝ → ℝ := fun t => ψ (y + t • u) - t * fderiv ℝ ψ y u - t ^ 2 / 2 * c
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, y + t • u ∈ closedBall y (δ / 2) := by
    intro t ht
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg ht.1]
    nlinarith [norm_nonneg u, ht.2]
  have hderiv : ∀ t : ℝ, HasDerivAt h (fderiv ℝ ψ (y + t • u) u - fderiv ℝ ψ y u - t * c) t := by
    intro t
    have hp : HasDerivAt (fun t : ℝ => y + t • u) u t := by
      simpa using ((hasDerivAt_id t).smul_const u).const_add y
    have hq := ((w572745 (y + t • u)).hasFDerivAt.comp_hasDerivAt t hp)
    have hl : HasDerivAt (fun t : ℝ => t * fderiv ℝ ψ y u) (fderiv ℝ ψ y u) t := by
      simpa using (hasDerivAt_id t).mul_const (fderiv ℝ ψ y u)
    have hs : HasDerivAt (fun t : ℝ => t ^ 2 / 2 * c) (t * c) t := by
      have := ((hasDerivAt_pow 2 t).div_const 2).mul_const c
      convert this using 1; ring
    exact (hq.sub hl).sub hs
  have hanti : AntitoneOn h (Icc 0 1) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 1)
      (fun t _ => (hderiv t).continuousAt.continuousWithinAt)
      (fun t _ => (hderiv t).hasDerivWithinAt) ?_
    intro t ht
    rw [interior_Icc] at ht
    have ht' : t ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self ht
    have w495259 := (convex_closedBall y (δ / 2)).norm_image_sub_le_of_norm_hasFDerivWithin_le hG w075897
      (mem_closedBall_self (by positivity)) (hmem t ht')
    have w312585 : G y = fderiv ℝ ψ y := by simp [G]
    rw [w312585, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht'.1] at w495259
    have w036682 : G (y + t • u) u - fderiv ℝ ψ y u ≤ ε * (t * ‖u‖) * ‖u‖ := by
      have := (G (y + t • u) - fderiv ℝ ψ y).le_opNorm u
      rw [sub_apply] at this
      calc _ ≤ |G (y + t • u) u - fderiv ℝ ψ y u| := le_abs_self _
        _ ≤ _ := this.trans (mul_le_mul_of_nonneg_right w495259 (norm_nonneg u))
    have w415612 : G (y + t • u) u = fderiv ℝ ψ (y + t • u) u - t * B u u := by
      simp [G, add_sub_cancel_left, map_smul]
    rw [w415612] at w036682
    have : fderiv ℝ ψ (y + t • u) u - fderiv ℝ ψ y u - t * c ≤ 0 := by
      simp only [c]; nlinarith
    exact this
  have w254759 := hanti (left_mem_Icc.2 zero_le_one) (right_mem_Icc.2 zero_le_one) zero_le_one
  simp only [h, zero_smul, add_zero, zero_mul, sub_zero, one_smul, one_mul, one_pow] at w254759
  simp only [c] at w254759
  linarith

private theorem w082667 (a p q α β γ : ℝ) :
    Real.circleAverage (fun ζ : ℂ => a + ζ.re * p + ζ.im * q +
      (ζ.re ^ 2 * α + ζ.re * ζ.im * β + ζ.im ^ 2 * γ)) 0 1 = a + (α + γ) / 2 := by
  have w795422 : ∀ θ : ℝ, (circleMap 0 1 θ).re = Real.cos θ := fun θ => by
    simp [circleMap, Complex.exp_ofReal_mul_I_re]
  have w588651 : ∀ θ : ℝ, (circleMap 0 1 θ).im = Real.sin θ := fun θ => by
    simp [circleMap, Complex.exp_ofReal_mul_I_im]
  rw [Real.circleAverage_def]
  simp only [w795422, w588651, smul_eq_mul]
  have hd : ∀ θ ∈ uIcc 0 (2 * Real.pi), HasDerivAt (fun θ => a * θ + p * Real.sin θ - q * Real.cos θ +
      α * (θ / 2 + Real.sin θ * Real.cos θ / 2) + β * (Real.sin θ ^ 2 / 2) +
      γ * (θ / 2 - Real.sin θ * Real.cos θ / 2))
      (a + Real.cos θ * p + Real.sin θ * q + (Real.cos θ ^ 2 * α +
        Real.cos θ * Real.sin θ * β + Real.sin θ ^ 2 * γ)) θ := by
    intro θ _
    have w759487 := hasDerivAt_id θ
    have hs := Real.hasDerivAt_sin θ
    have hc := Real.hasDerivAt_cos θ
    have w890153 := hs.mul hc
    have w344415 := hs.pow 2
    have := (((((w759487.const_mul a).add (hs.const_mul p)).sub (hc.const_mul q)).add
      (((w759487.div_const 2).add (w890153.div_const 2)).const_mul α)).add
      ((w344415.div_const 2).const_mul β)).add (((w759487.div_const 2).sub (w890153.div_const 2)).const_mul γ)
    refine this.congr_deriv ?_
    simp only [Nat.cast_ofNat]
    linear_combination (-(α + γ) / 2) * Real.sin_sq_add_cos_sq θ
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (by
    apply Continuous.intervalIntegrable; fun_prop)]
  simp only [Real.sin_two_pi, Real.cos_two_pi, Real.sin_zero, Real.cos_zero]
  field_simp
  ring

section w206673

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

omit [NormedSpace ℂ E] in
private theorem w185246 {f : E → ℝ} {s : Set E} {x : E}
    (h : UpperSemicontinuousWithinAt f s x) (hs : s ∈ 𝓝 x) : UpperSemicontinuousAt f x := by
  intro c hc
  have := h c hc
  rwa [nhdsWithin_eq_nhds.2 hs] at this

private theorem w010754 (ζ : ℂ) (x : E) :
    ζ • x = ζ.re • x + ζ.im • (I • x) := by
  conv_lhs => rw [← Complex.re_add_im ζ]
  rw [add_smul, mul_smul, Complex.coe_smul, Complex.coe_smul]

private theorem w800788 {Ω : Set E} {w : E → ℝ} (w976298 : IsOpen Ω) (hw : w735272 Ω w)
    {y : E} (hy : y ∈ Ω) {ψ : E → ℝ} (hψ : ContDiff ℝ ∞ ψ) (hmax : IsLocalMax (w - ψ) y) (v : E) :
    0 ≤ w292380 ψ y v := by
  by_contra hneg
  rw [not_le] at hneg
  set L := w292380 ψ y v
  set B := fderiv ℝ (fderiv ℝ ψ) y
  set D := fderiv ℝ ψ y
  have w573381 : v ≠ 0 := by
    rintro rfl
    simp [L, w292380] at hneg
  have w865778 : 0 < ‖v‖ := norm_pos_iff.2 w573381
  set ε := -L / ‖v‖ ^ 2 with w262948
  have hε : 0 < ε := div_pos (by linarith) (by positivity)
  obtain ⟨ρ, hρ, hT⟩ := w665249 (hψ.of_le (by norm_num)) y hε
  obtain ⟨b, hb⟩ := hw.1.2 y hy
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1
    ((hmax.and hb).and (w976298.mem_nhds hy))
  set t := min ρ (δ / 2) with ht
  have w217079 : 0 < t := lt_min hρ (by positivity)
  set r := t / ‖v‖
  have w967578 : 0 < r := div_pos w217079 w865778
  set x : E := r • v
  have hx : ‖x‖ = t := by
    simp only [x, norm_smul, Real.norm_eq_abs, abs_of_pos w967578, r]
    field_simp
  have w660186 : ∀ ζ : ℂ, ‖ζ‖ ≤ 1 → y + ζ • x ∈ ball y δ := by
    intro ζ hζ
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, hx]
    calc ‖ζ‖ * t ≤ 1 * t := by gcongr
      _ ≤ δ / 2 := by rw [one_mul]; exact min_le_right _ _
      _ < δ := by linarith
  have hD : ∀ ζ ∈ closedBall (0 : ℂ) 1, y + ζ • x ∈ Ω := fun ζ hζ =>
    (hball _ (w660186 ζ (by simpa using hζ))).2
  have w905566 := hw.2 y x hD
  set Q : ℂ → ℝ := fun ζ => (w y + ε * ‖x‖ ^ 2 / 2) + ζ.re * D x + ζ.im * D (I • x) +
    (ζ.re ^ 2 * (B x x / 2) + ζ.re * ζ.im * ((B x (I • x) + B (I • x) x) / 2) +
      ζ.im ^ 2 * (B (I • x) (I • x) / 2))
  have hQ : ∀ ζ : ℂ, ‖ζ‖ = 1 → w (y + ζ • x) ≤ Q ζ := by
    intro ζ hζ
    have h1 := (hball _ (w660186 ζ hζ.le)).1
    have hloc : w (y + ζ • x) ≤ w y - ψ y + ψ (y + ζ • x) := by
      have := h1.1; simp only [Pi.sub_apply] at this; linarith
    have hnx : ‖ζ • x‖ = ‖x‖ := by rw [norm_smul, hζ, one_mul]
    have hT' := hT (ζ • x) (by rw [hnx, hx]; exact min_le_left _ _)
    rw [hnx] at hT'
    have w354342 : D (ζ • x) + B (ζ • x) (ζ • x) / 2 = ζ.re * D x + ζ.im * D (I • x) +
        (ζ.re ^ 2 * (B x x / 2) + ζ.re * ζ.im * ((B x (I • x) + B (I • x) x) / 2) +
          ζ.im ^ 2 * (B (I • x) (I • x) / 2)) := by
      rw [w010754 ζ x]
      simp only [map_add, map_smul, add_apply, smul_apply,
        smul_eq_mul]
      ring
    simp only [Q]
    linarith
  have w102328 : Continuous Q := by fun_prop
  have w061138 : CircleIntegrable Q 0 1 := w102328.continuousOn.circleIntegrable zero_le_one
  have w116273 : CircleIntegrable (fun ζ => w (y + ζ • x)) 0 1 := by
    have hmeas : Measurable (fun θ => w (y + circleMap 0 1 θ • x)) := by
      refine UpperSemicontinuous.measurable (fun θ => ?_)
      have hm : y + circleMap 0 1 θ • x ∈ Ω := hD _ (by simp)
      exact UpperSemicontinuousAt.comp (f := w) (g := fun θ => y + circleMap 0 1 θ • x)
        (w185246 (hw.1.1 _ hm) (w976298.mem_nhds hm)) (by fun_prop)
    refine IntervalIntegrable.mono_fun' (g := fun θ => |b| + |Q (circleMap 0 1 θ)|)
      (by apply Continuous.intervalIntegrable; fun_prop) hmeas.aestronglyMeasurable
      (Eventually.of_forall fun θ => ?_)
    have hs : ‖circleMap 0 1 θ‖ = 1 := by simp
    have h1 := hQ _ hs
    have h2 := (hball _ (w660186 _ hs.le)).1.2
    show ‖w (y + circleMap 0 1 θ • x)‖ ≤ |b| + |Q (circleMap 0 1 θ)|
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> cases abs_cases b <;> cases abs_cases (Q (circleMap 0 1 θ)) <;> linarith
  have hmono : Real.circleAverage (fun ζ => w (y + ζ • x)) 0 1 ≤ Real.circleAverage Q 0 1 :=
    Real.circleAverage_mono w116273 w061138 (fun ζ hζ => hQ ζ (by simpa using hζ))
  have w130404 : Real.circleAverage Q 0 1 = w y + ε * ‖x‖ ^ 2 / 2 +
      (B x x / 2 + B (I • x) (I • x) / 2) / 2 := w082667 _ _ _ _ _ _
  have w052155 : (B x x + B (I • x) (I • x)) / 4 = r ^ 2 * L := by
    simp only [x, L, w292380, B]
    rw [smul_comm I r v]
    simp only [map_smul, smul_apply, smul_eq_mul]
    ring
  have hxv : ‖x‖ = r * ‖v‖ := by
    simp only [x, norm_smul, Real.norm_eq_abs, abs_of_pos w967578]
  have hfin : ε * ‖x‖ ^ 2 / 2 = -(r ^ 2 * L) / 2 := by
    rw [hxv, w262948]; field_simp
  have w444464 : r ^ 2 * L < 0 := mul_neg_of_pos_of_neg (by positivity) hneg
  linarith

end w206673

theorem w638090 {n : ℕ} {Ω : Set (v506607 n)} {w : v506607 n → ℝ} (w976298 : IsOpen Ω)
    (hw : w735272 Ω w) : w871701 Ω w :=
  fun _ hy _ hψ hmax v => w800788 w976298 hw hy hψ hmax v

end w439130.w772194.w440607
