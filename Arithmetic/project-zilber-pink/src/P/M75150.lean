import P.M44192

set_option autoImplicit false

noncomputable section
namespace w228282.B
open Matrix Complex w810138 Filter Topology

variable {g r M : ℕ}

theorem w606702 {ι : Type} [Fintype ι] (e : ι ≃ ι) {x y : ι → ℂ} {a : ℝ} (ha : 0 ≤ a)
    (h : ∀ i, ‖y (e i)‖ = a * ‖x i‖) : ‖y‖ = a * ‖x‖ := by
  refine le_antisymm ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_) ?_
  · rw [← e.apply_symm_apply i, h]
    exact mul_le_mul_of_nonneg_left (norm_le_pi_norm x _) ha
  · rw [← Real.norm_of_nonneg ha, ← norm_smul]
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => ?_
    rw [Pi.smul_apply, norm_smul, Real.norm_of_nonneg ha, ← h]
    exact norm_le_pi_norm y _

theorem w380607 {Y : ℝ} (hY : 2 ≤ Y) : 1 / 2 ≤ Real.log Y := by
  linarith [Real.log_le_log two_pos hY, Real.log_two_gt_d9]

theorem w297706 {a b Y t : ℝ} (ha : 0 < a) (hb : 0 < b) (hY : 2 ≤ Y) (h : a ≤ Y * (b * Real.exp (-t))) :
    t ≤ (1 + 2 * |Real.log b - Real.log a|) * Real.log Y := by
  have h1 := Real.log_le_log ha h
  rw [Real.log_mul (by linarith) (by positivity), Real.log_mul hb.ne' (Real.exp_ne_zero _), Real.log_exp] at h1
  nlinarith [le_abs_self (Real.log b - Real.log a),
    mul_le_mul_of_nonneg_left (w380607 hY) (abs_nonneg (Real.log b - Real.log a))]

def v724991 (𝒯 : Finset (Finset (w529675 g M))) (Y : ℝ) (x : w247873 g r M → ℂ) : Prop :=
  (∃ U ∈ 𝒯, ‖x‖ ^ 4 ^ g ≤ Y * ‖∏ c ∈ U, x (none, c)‖) ∧ ∀ o, ‖x‖ ≤ Y * ‖fun c => x (o, c)‖

variable {c₀ Y : ℝ} {𝒯 : Finset (Finset (w529675 g M))}

theorem w925694 {x y : w247873 g r M → ℂ} {a : ℝ} (ha : 0 ≤ a) (h1 : ‖y‖ = a * ‖x‖)
    (h2 : ∀ o, ‖fun c => y (o, c)‖ = a * ‖fun c => x (o, c)‖)
    (h3 : ∀ U ∈ 𝒯, ∃ U' ∈ 𝒯, ‖∏ c ∈ U', y (none, c)‖ = a ^ 4 ^ g * ‖∏ c ∈ U, x (none, c)‖) (h : v724991 𝒯 Y x) :
    v724991 𝒯 Y y := by
  obtain ⟨⟨U, hU, w456038⟩, w475049⟩ := h
  obtain ⟨U', hU', e⟩ := h3 U hU
  refine ⟨⟨U', hU', ?_⟩, fun o => ?_⟩
  · rw [h1, e, mul_pow, mul_left_comm]
    exact mul_le_mul_of_nonneg_left w456038 (by positivity)
  · rw [h1, h2, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (w475049 o) ha

theorem w921126 (hc : ∀ U ∈ 𝒯, U.card = 4 ^ g) (s : ℂ) {x : w247873 g r M → ℂ} (h : v724991 𝒯 Y x) : v724991 𝒯 Y (s • x) :=
  w925694 (norm_nonneg s) (norm_smul _ _) (fun o => norm_smul s fun c => x (o, c)) (fun U hU => ⟨U, hU, by
    simp only [Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const, hc U hU, norm_mul, norm_pow]⟩) h

theorem w223346 {K : Set (w247873 g r M → ℂ)} (hK : IsCompact K) (h : ∀ x ∈ K, w932892 𝒯 x) :
    ∃ Y, 2 ≤ Y ∧ ∀ x ∈ K, v724991 𝒯 Y x := by
  have mono : ∀ {Y Y' : ℝ} {x : w247873 g r M → ℂ}, Y ≤ Y' → v724991 𝒯 Y x → v724991 𝒯 Y' x := fun l ⟨⟨U, hU, w456038⟩, w475049⟩ =>
    ⟨⟨U, hU, w456038.trans (mul_le_mul_of_nonneg_right l (norm_nonneg _))⟩,
      fun o => (w475049 o).trans (mul_le_mul_of_nonneg_right l (norm_nonneg _))⟩
  refine hK.induction_on (p := fun S => ∃ Y, 2 ≤ Y ∧ ∀ x ∈ S, v724991 𝒯 Y x) ⟨2, le_rfl, fun _ h => h.elim⟩
    (fun S S' l ⟨Y, h1, h2⟩ => ⟨Y, h1, fun x hx => h2 x (l hx)⟩)
    (fun S S' ⟨Y, h1, h2⟩ ⟨Y', _, h2'⟩ => ⟨max Y Y', le_max_of_le_left h1, fun x hx =>
      hx.elim (fun hx => mono (le_max_left _ _) (h2 x hx)) fun hx => mono (le_max_right _ _) (h2' x hx)⟩)
    fun x hx => ?_
  obtain ⟨⟨U, hU, w456038⟩, w475049⟩ := h x hx
  have ev : ∀ a b : ℝ, 0 < b → ∀ᶠ Y : ℝ in atTop, a < Y * b := fun a b hb =>
    (tendsto_id.atTop_mul_const hb).eventually_gt_atTop a
  obtain ⟨Y, w223984, y2, w501625⟩ := ((eventually_ge_atTop (2 : ℝ)).and ((ev (‖x‖ ^ 4 ^ g) _ (norm_pos_iff.2 w456038)).and
    (eventually_all.2 fun o => ev ‖x‖ ‖fun c => x (o, c)‖ (norm_pos_iff.2 (Function.ne_iff.2 (w475049 o)))))).exists
  have e1 : ∀ᶠ y in 𝓝 x, ‖y‖ ^ 4 ^ g < Y * ‖∏ c ∈ U, y (none, c)‖ :=
    ContinuousAt.eventually_lt (continuous_norm.pow _).continuousAt
      (continuous_const.mul (continuous_finset_prod U fun c _ => continuous_apply (none, c)).norm).continuousAt y2
  have e2 : ∀ᶠ y in 𝓝 x, ∀ o, ‖y‖ < Y * ‖fun c => y (o, c)‖ := eventually_all.2 fun o =>
    ContinuousAt.eventually_lt continuous_norm.continuousAt
      (continuous_const.mul (continuous_pi fun c => continuous_apply (o, c)).norm).continuousAt (w501625 o)
  exact ⟨_, mem_nhdsWithin_of_mem_nhds (e1.and e2), Y, w223984, fun y hy => ⟨⟨U, hU, hy.1.le⟩, fun o => (hy.2 o).le⟩⟩

namespace v479324
variable (X : v479324)
include X

theorem w559596 (hG : w767388 g M c₀ 𝒯) {γ : w467740 (g + r)} (h : w419489 γ) {T : w300491 (g + r)} (hT : T ∈ w982834 g r)
    (hy : v724991 𝒯 Y (co M T)) : v724991 𝒯 Y (co M (v089970 γ.1 T)) := by
  have hM := hG.w441847.1
  obtain ⟨e, he, H⟩ := X.mono (r := r) hG
  obtain ⟨π, ζ, z, -, H⟩ := H γ h
  obtain ⟨s, -, w410163⟩ := H T hT
  have hk : ∀ k, ‖co M (v089970 γ.1 T) (k.1, π k.1 k.2)‖ = ‖s‖ * ‖co M T k‖ := fun k => by
    rw [w410163, norm_mul, norm_mul, norm_eq_one_of_pow_eq_one (z k) he.ne', mul_one]
  have h2 : ∀ o, ‖fun c => co M (v089970 γ.1 T) (o, c)‖ = ‖s‖ * ‖fun c => co M T (o, c)‖ := fun o =>
    w606702 (π o) (norm_nonneg _) fun c => hk (o, c)
  refine w925694 (norm_nonneg s) (w606702 (Equiv.prodCongrRight π) (norm_nonneg _) hk) h2 (fun U hU => ?_) hy
  obtain ⟨-, γ₀, b, c, -, e'⟩ := (X.w066881 g r).2.2.1 γ h
  obtain ⟨π', ζ', z', hU', H'⟩ := hG.base.mono γ₀
  obtain ⟨s', -, es'⟩ := H' (v918804 T) hT.2
  have hk' : ∀ i, ‖w814753 M (v089970 γ₀.1 (v918804 T)) (π' i)‖ = ‖s'‖ * ‖w814753 M (v918804 T) i‖ := fun i => by
    rw [es', norm_mul, norm_mul, norm_eq_one_of_pow_eq_one (z' i) (by positivity), mul_one]
  have h3 := h2 none
  simp only [w521492 (X.w893910 h hT).1, w521492 hT.1, (X.w726765 h e' hT).1] at h3 ⊢
  have h4 : ‖s'‖ = ‖s‖ := mul_right_cancel₀ (norm_ne_zero_iff.2 ((X.a2 g M 𝒯 hG.w441847).2.2.2.1 (v918804 T) hT.2))
    ((w606702 π' (norm_nonneg _) hk').symm.trans h3)
  refine ⟨_, hU' U hU, ?_⟩
  simp only [Finset.prod_map, Equiv.coe_toEmbedding, norm_prod, hk', Finset.prod_mul_distrib, Finset.prod_const,
    hG.base.card U hU, h4]

theorem w979464 (hG : w767388 g M c₀ 𝒯) : ∃ C : ℝ, ∀ T ∈ w982834 g r, v354052 c₀ (v918804 T) → ∀ Y, 2 ≤ Y →
    v724991 𝒯 Y (co M T) → w893002 (v918804 T) ≤ C * Real.log Y ∧ ∀ i j, |(w833695 T i j).im| ≤ C * Real.log Y := by
  obtain ⟨C₁, δ, hδ, hd⟩ := hG.base.decay
  obtain ⟨C₂, hC₂, hl⟩ := hG.low
  obtain ⟨K₁, e₁⟩ : ∃ K, K = (1 + 2 * |Real.log C₁ - Real.log (δ ^ 4 ^ g)|) / δ := ⟨_, rfl⟩
  obtain ⟨K₂, e₂⟩ : ∃ K, K = 1 + 2 * |Real.log C₂ - Real.log δ| := ⟨_, rfl⟩
  obtain ⟨K₃, e₃⟩ : ∃ K, K = 1 + 2 * |Real.log C₁ - Real.log 1| := ⟨_, rfl⟩
  refine ⟨K₁ + 2 * (K₂ + K₃ + C₂ * (2 + K₁)), fun T hT hr Y hY ⟨⟨U, hU, w456038⟩, w475049⟩ => ?_⟩
  obtain ⟨⟨i₀, d1⟩, d2, d3⟩ := hd _ hr
  have hC₁ : 0 < C₁ := hδ.trans_le (d1.trans (d2 i₀))
  have w597482 : 0 ≤ Y := by linarith
  have hL := w380607 hY
  have n1 : δ ≤ ‖co M T‖ := d1.trans (w521492 hT.1 i₀ ▸ norm_le_pi_norm (co M T) (none, i₀))
  have w570428 : ‖co M T‖ ≤ Y * C₁ := (w475049 none).trans (mul_le_mul_of_nonneg_left
    ((pi_norm_le_iff_of_nonneg hC₁.le).2 fun c => by rw [w521492 hT.1]; exact d2 c) w597482)
  simp only [w521492 hT.1] at w456038
  have t1 : w893002 (v918804 T) ≤ K₁ * Real.log Y := by
    rw [e₁, div_mul_eq_mul_div, le_div_iff₀' hδ]
    exact w297706 (pow_pos hδ _) hC₁ hY
      ((pow_le_pow_left₀ hδ.le n1 _).trans (w456038.trans (mul_le_mul_of_nonneg_left (d3 U hU) w597482)))
  have p1 : 0 ≤ K₁ * Real.log Y := mul_nonneg (by rw [e₁]; positivity) (by linarith)
  have p2 : 0 ≤ K₂ * Real.log Y := mul_nonneg (by rw [e₂]; positivity) (by linarith)
  have w042049 : 0 ≤ K₃ * Real.log Y := mul_nonneg (by rw [e₃]; positivity) (by linarith)
  have w182631 : 0 ≤ C₂ * (2 * Real.log Y + K₁ * Real.log Y) := mul_nonneg hC₂.le (by linarith)
  have hI : ∀ o, |(w914363 (w833695 T) o).im| ≤ (K₂ + K₃ + C₂ * (2 + K₁)) * Real.log Y := fun o => by
    have hb : ‖fun c => co M T (o, c)‖ =
        Real.exp (-(Real.pi * (w914363 (w833695 T) o).im)) * ‖v892529 M (v918804 T) (w340883 T *ᵥ w097175 o)‖ :=
      w606702 (Equiv.refl _) (Real.exp_pos _).le fun c => by
        rw [Equiv.refl_apply, w742262 hT, norm_mul, w023310, mul_comm, div_ofNat_im]
        congr 3; ring
    have hb' : ‖fun c => co M T (o, c)‖ ≤ ‖co M T‖ :=
      (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun c => norm_le_pi_norm _ _
    obtain ⟨l1, w079641⟩ := hl _ hr (w340883 T *ᵥ w097175 o)
    generalize (w914363 (w833695 T) o).im = w at hb ⊢
    have u1 := w297706 (t := Real.pi * w) hδ hC₂ hY (n1.trans ((w475049 o).trans (mul_le_mul_of_nonneg_left (by
      rw [hb, mul_comm]; exact mul_le_mul_of_nonneg_right w079641 (Real.exp_pos _).le) w597482)))
    have w780697 := w297706 (t := -(Real.pi * w) + -(C₂ * (1 + w893002 (v918804 T)))) one_pos hC₁ hY (by
      rw [Real.exp_neg, ← mul_assoc, ← div_eq_mul_inv, one_le_div (Real.exp_pos _), Real.exp_add]
      exact (mul_le_mul_of_nonneg_left l1 (Real.exp_pos _).le).trans (hb.ge.trans (hb'.trans w570428)))
    rw [← e₂] at u1
    rw [← e₃] at w780697
    have w991243 : C₂ * (1 + w893002 (v918804 T)) ≤ C₂ * (2 * Real.log Y + K₁ * Real.log Y) :=
      mul_le_mul_of_nonneg_left (by linarith) hC₂.le
    have u4 : |Real.pi * w| ≤ (K₂ + K₃ + C₂ * (2 + K₁)) * Real.log Y := abs_le.2 ⟨by linarith, by linarith⟩
    rw [abs_mul, abs_of_pos Real.pi_pos] at u4
    exact (le_mul_of_one_le_left (abs_nonneg _) (by linarith [Real.pi_gt_three])).trans u4
  refine ⟨by linarith, fun i j => ?_⟩
  rcases v969489 ((X.w894543 g r).1 T hT).2.1 i j with h | ⟨o, h⟩
  · rw [h]; linarith [hI (v201174 i)]
  · have h1 := congrArg im h
    simp only [mul_im, re_ofNat, im_ofNat, zero_mul, add_zero, sub_im] at h1
    have a1 := abs_le.1 (hI o)
    have a2 := abs_le.1 (hI (v201174 i))
    have a3 := abs_le.1 (hI (v201174 j))
    exact abs_le.2 ⟨by linarith [a1.1, a2.2, a3.2], by linarith [a1.2, a2.1, a3.1]⟩

theorem w652765 {γ : w467740 (g + r)} (h : w419489 γ) : ContinuousOn (v089970 γ.1) (w982834 g r) := by
  obtain ⟨-, γ₀, b, c, -, e⟩ := (X.w066881 g r).2.2.1 γ h
  obtain ⟨-, -, -, c1, c2, w915672, -⟩ := X.w894543 g r
  have c0 : ContinuousOn (fun T : w300491 (g + r) => v089970 γ₀.1 (v918804 T)) (w982834 g r) := by
    simp only [(X.w079641 g).1]
    exact ((X.w079641 g).2.2.2 _ ((X.w079641 g).2.1 γ₀).1).1.comp (continuous_id.matrix_submatrix _ _).continuousOn
      fun T hT => hT.2
  refine ContinuousOn.congr ?_ fun T hT => X.w411693 h e hT
  generalize toR (v886128 γ₀.1) = A
  generalize w343542 (b.map Int.cast) = B
  generalize w343542 ((2 : ℚ)⁻¹ • c.map Int.cast) = C
  have w905775 : Continuous fun v : w772616 g r ℝ => A * v := continuous_const.matrix_mul continuous_id
  have w548892 : Continuous fun v : w772616 g r ℝ => (A * v)ᵀ * J (Fin g) ℝ * B - Bᵀ * J (Fin g) ℝ * (A * v) :=
    ((w905775.matrix_transpose.matrix_mul continuous_const).matrix_mul continuous_const).sub
      (continuous_const.matrix_mul w905775)
  have w421463 : Continuous fun v : w772616 g r ℝ => (2 : ℝ)⁻¹ • w601501 B (A * v) := w548892.const_smul (2 : ℝ)⁻¹
  have w550517 : Continuous fun v : w772616 g r ℝ => C + (2 : ℝ)⁻¹ • w601501 B (A * v) := continuous_const.add w421463
  have w383179 : Continuous fun v : w772616 g r ℝ => v708981 (C + (2 : ℝ)⁻¹ • w601501 B (A * v)) := w550517.matrix_map continuous_ofReal
  exact w915672.comp_continuousOn (c0.prodMk (((w905775.comp_continuousOn c1).add continuousOn_const).prodMk
    (c2.add (w383179.comp_continuousOn c1))))

theorem v397461 (hG : w767388 g M c₀ 𝒯) (K : Set (w247873 g r M → ℂ)) (hK : IsCompact K) (hO : ∀ x ∈ K, w932892 𝒯 x) :
    ∃ K' ⊆ w982834 g r, IsCompact K' ∧ ∀ T ∈ w982834 g r, ∀ s : ℂ, s • co M T ∈ K → T ∈ w059429 (w457624 g r M) K' := by
  classical
  obtain ⟨Y, hY, w275887⟩ := w223346 hK hO
  obtain ⟨C, hC⟩ := X.w979464 (r := r) hG
  obtain ⟨G, hGf⟩ := X.w276259 (g := g) (r := r) hG.w441847.1 (dvd_trans ⟨2, rfl⟩ hG.w441847.2.1)
  have w450000 : IsCompact ((fun p : w300491 g × w772616 g r ℝ × w300491 r => v749107 p.1 p.2.1 p.2.2) ''
      ({τ | v354052 c₀ τ ∧ w893002 τ ≤ C * Real.log Y} ×ˢ (Metric.closedBall (0 : ℝ) 1).matrix ×ˢ
        ((Metric.closedBall (0 : ℂ) (1 + C * Real.log Y)).matrix ∩ {s | sᵀ = s}))) :=
    (((X.w550863 g).2.2.1 _ _ hG.red.1).prod ((isCompact_closedBall _ _).matrix.prod
      ((isCompact_closedBall _ _).matrix.inter_right (isClosed_eq continuous_id.matrix_transpose continuous_id)))).image
      (X.w894543 g r).2.2.2.2.2.1
  generalize hK₀ : (fun p : w300491 g × w772616 g r ℝ × w300491 r => v749107 p.1 p.2.1 p.2.2) '' _ = K₀ at w450000
  have w456038 : K₀ ⊆ w982834 g r := by
    rw [← hK₀]
    rintro _ ⟨p, hp, rfl⟩
    exact ((X.w894543 g r).2.1 _ hp.1.1.1 _ _ hp.2.2.2).1
  refine ⟨⋃ γ ∈ G.filter w419489, v089970 γ.1 '' K₀, Set.iUnion₂_subset fun γ hγ => ?_, (G.filter w419489).isCompact_biUnion
    fun γ hγ => w450000.image_of_continuousOn ((X.w652765 (Finset.mem_filter.1 hγ).2).mono w456038), fun T hT s hs => ?_⟩
  · rintro _ ⟨S, hS, rfl⟩
    exact X.w893910 (Finset.mem_filter.1 hγ).2 (w456038 hS)
  have s0 : s ≠ 0 := fun e => by
    obtain ⟨c, hc⟩ := (hO _ hs).2 none
    exact hc (by rw [e, zero_smul]; rfl)
  have hy := w921126 hG.base.card s⁻¹ (w275887 _ hs)
  rw [inv_smul_smul₀ s0] at hy
  obtain ⟨γ, h, m1, w066881, w894543, w258653⟩ := (X.w894543 g r).2.2.2.2.2.2 c₀ hG.red.2 T hT
  obtain ⟨w747348, w583709⟩ := hC _ m1 w066881 Y hY (X.w559596 hG h hT hy)
  obtain ⟨γ', g1, g2, w731638⟩ := (hGf _ (X.w208700 h)).2
  have w969539 := (hGf γ' g2).1 _ w731638
  have w120277 := ((X.w400932 _).1 w969539).1
  refine ⟨_, w969539, v089970 γ'.1 (v089970 γ.1 T), Set.mem_biUnion (Finset.mem_filter.2 ⟨g1, g2⟩) ⟨_, ?_, rfl⟩, ?_⟩
  · rw [← hK₀]
    exact ⟨(_, _, _), ⟨⟨w066881, w747348⟩, fun i j => mem_closedBall_zero_iff.2 (w894543 i j), fun i j => mem_closedBall_zero_iff.2
      ((norm_le_abs_re_add_abs_im _).trans (add_le_add (w258653 i j) (w583709 i j))), ((X.w894543 g r).1 _ m1).2.1⟩,
      ((X.w894543 g r).1 _ m1).1⟩
  · rw [← X.w963817 w120277 g2 m1, ← X.w963817 (X.w698765 w120277 g2) h hT,
      show γ' * (γ'⁻¹ * γ⁻¹) * γ'⁻¹ * γ' * γ = 1 by group, X.v834731]

theorem w841755 : w701186 := by
  intro g r M c 𝒯 hG
  have h2 : 2 ∣ M := dvd_trans ⟨2, rfl⟩ hG.w441847.2.1
  refine ⟨fun T hT => ⟨?_, fun o => ?_⟩, X.mono hG, X.w400932, X.w276259 hG.w441847.1 h2, X.w602365 hG, X.v709014 hG, X.w729444 hG, ?_,
    X.v397461 hG⟩
  · simp only [w521492 hT.1]
    exact hG.base.w344779 _ hT.2
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 ((X.hf g M hG.w441847.1 h2 (v918804 T) hT.2).1 (w340883 T *ᵥ w097175 o))
    exact ⟨i, by rw [w742262 hT]; exact mul_ne_zero hi (w714227 _)⟩
  · obtain ⟨C, hC⟩ := X.w979464 (r := r) hG
    refine ⟨C, fun T hT U hU Y hY w456038 w475049 i j => ?_⟩
    obtain ⟨γ, h, m1, w066881, -⟩ := (X.w894543 g r).2.2.2.2.2.2 c hG.red.2 T hT
    obtain ⟨-, γ₀, b, c', -, e⟩ := (X.w066881 g r).2.2.1 γ h
    have := (hC _ m1 w066881 Y hY (X.w559596 hG h hT ⟨⟨U, hU, w456038⟩, w475049⟩)).2 i j
    rwa [(X.w726765 h e hT).2.2, Matrix.add_apply, add_im, v708981, Matrix.map_apply, ofReal_im, add_zero] at this

end v479324

theorem w702095 (w079641 : v972529) (a2 : v011509) (w550863 : w526792) (m1 : w819929) (w066881 : w867821) (w894543 : w907858) (w258653 : w781981) (hf : w811979) (w747348 : w971503)
    (law : w874812) : w701186 := v479324.w841755 ⟨w079641, a2, w550863, m1, w066881, w894543, w258653, hf, w747348, law⟩

end w228282.B
