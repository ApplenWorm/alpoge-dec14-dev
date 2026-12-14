module
public import P.M74964

@[expose] public section

namespace w387988.w179665

open w351061 Real UpperHalfPlane CongruenceSubgroup Filter Topology
open Function (Periodic)
open scoped Pointwise
open scoped MatrixGroups ModularForm

lemma w531581 (x : ℂ) (n : ℕ) : ‖x / n‖ ≤ ‖x‖ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [norm_div, Complex.norm_natCast]
    exact div_le_self (norm_nonneg _) (by exact_mod_cast hn)

theorem v084711 {h : ℝ} (hh : 0 < h) {c : ℕ → ℂ}
    (hc : ∀ τ : ℍ, Summable fun n ↦ c n * Periodic.qParam h τ ^ n) :
    ∀ r : ℝ, 0 ≤ r → r < 1 → Summable fun n ↦ ‖c n‖ * r ^ n := by
  intro r hr0 hr1
  set r₀ : ℝ := (1 + r) / 2 with w441999
  have hr₀ : 0 < r₀ := by positivity
  have w160203 : r₀ < 1 := by linarith
  have w434882 : r ≤ r₀ := by linarith
  set t : ℝ := -(h / (2 * π)) * Real.log r₀ with w467053
  have w463900 : Real.log r₀ < 0 := Real.log_neg hr₀ w160203
  have ht : 0 < t := by
    have : 0 < h / (2 * π) := by positivity
    rw [w467053]
    nlinarith
  let τ : ℍ := ⟨t * Complex.I, by simpa using ht⟩
  have hq : ‖Periodic.qParam h (τ : ℂ)‖ = r₀ := by
    rw [Periodic.norm_qParam]
    have w588651 : (τ : ℂ).im = t := by simp [τ]
    rw [w588651, show -2 * π * t / h = Real.log r₀ by rw [w467053]; field_simp]
    exact Real.exp_log hr₀
  have hs := summable_norm_iff.mpr (hc τ)
  refine Summable.of_nonneg_of_le (fun n ↦ by positivity) (fun n ↦ ?_) hs
  rw [norm_mul, norm_pow, hq]
  gcongr

theorem w543857 {c : ℕ → ℂ}
    (hc : ∀ r : ℝ, 0 ≤ r → r < 1 → Summable fun n ↦ ‖c n‖ * r ^ n) :
    AnalyticOnNhd ℂ (fun q : ℂ ↦ ∑' n : ℕ, c n / n * q ^ n) (Metric.ball 0 1) := by
  intro q hq
  rw [mem_ball_zero_iff] at hq
  set r : ℝ := (1 + ‖q‖) / 2 with hr
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := by linarith
  have hqr : ‖q‖ < r := by linarith
  refine DifferentiableOn.analyticAt (s := Metric.ball 0 r) ?_
    (Metric.isOpen_ball.mem_nhds (by simpa using hqr))
  refine Complex.differentiableOn_tsum_of_summable_norm (hc r hr0 hr1) (fun n ↦ ?_)
    Metric.isOpen_ball (fun n w hw ↦ ?_)
  · fun_prop
  · rw [mem_ball_zero_iff] at hw
    rw [norm_mul, norm_pow]
    gcongr
    exact w531581 _ _

lemma w380354 {h : ℝ} {c : ℕ → ℂ} (hc0 : c 0 = 0) (n : ℕ) (w : ℂ) :
    HasDerivAt (fun z ↦ c n / n * Periodic.qParam h z ^ n)
      (2 * π * Complex.I / h * (c n * Periodic.qParam h w ^ n)) w := by
  have hq : HasDerivAt (Periodic.qParam h) (Periodic.qParam h w * (2 * π * Complex.I * 1 / h)) w :=
    (((hasDerivAt_id w).const_mul (2 * π * Complex.I)).div_const (h : ℂ)).cexp
  refine ((hq.pow n).const_mul (c n / n)).congr_deriv ?_
  rcases n with _ | m
  · simp [hc0]
  · have hm : ((m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
    field_simp
    push_cast
    ring

theorem w783597 {h : ℝ} (hh : 0 < h) {c : ℕ → ℂ} (hc0 : c 0 = 0)
    (hc : ∀ r : ℝ, 0 ≤ r → r < 1 → Summable fun n ↦ ‖c n‖ * r ^ n) {z : ℂ} (hz : 0 < z.im) :
    HasDerivAt (fun w ↦ ∑' n : ℕ, c n / n * Periodic.qParam h w ^ n)
      (2 * π * Complex.I / h * ∑' n : ℕ, c n * Periodic.qParam h z ^ n) z := by
  set s : ℝ := z.im / 2 with w333378
  have hs : 0 < s := by positivity
  have w240261 : s < z.im := by linarith
  set r : ℝ := Real.exp (-2 * π * s / h) with w125413
  have hr0 : 0 ≤ r := (Real.exp_pos _).le
  have hr1 : r < 1 := by
    have h1 : -2 * π * s / h < 0 := div_neg_of_neg_of_pos (by nlinarith [pi_pos]) hh
    rw [w125413]
    exact (Real.exp_lt_exp.mpr h1).trans_eq Real.exp_zero
  have hbound : ∀ w : ℂ, s < w.im → ‖Periodic.qParam h w‖ ≤ r := by
    intro w hw
    rw [Periodic.norm_qParam, w125413]
    exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by nlinarith [pi_pos]) hh.le)
  have hopen : IsOpen {w : ℂ | s < w.im} := isOpen_lt continuous_const Complex.continuous_im
  have key := hasDerivAt_tsum_of_isPreconnected (u := fun n ↦ 2 * π / h * (‖c n‖ * r ^ n))
    ((hc r hr0 hr1).mul_left _) hopen (convex_halfSpace_im_gt s).isPreconnected
    (fun n w _ ↦ w380354 (h := h) hc0 n w) (fun n w hw ↦ ?_) w240261 ?_ w240261
  · rwa [tsum_mul_left] at key
  · have hw' := hbound w hw
    rw [norm_mul, norm_mul, norm_pow]
    have h2 : ‖(2 * π * Complex.I / h : ℂ)‖ = 2 * π / h := by
      rw [norm_div, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, norm_mul,
        Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg pi_pos.le,
        Real.norm_of_nonneg hh.le]
    rw [h2]
    gcongr
  · refine Summable.of_norm_bounded (hc r hr0 hr1) (fun n ↦ ?_)
    rw [norm_mul, norm_pow]
    gcongr
    · exact w531581 _ _
    · exact hbound z w240261

theorem w605795 {F : ℂ → ℂ} (hF : ∀ z : ℂ, 0 < z.im → HasDerivAt F 0 z)
    (τ τ' : ℍ) : F τ = F τ' :=
  isOpen_upperHalfPlaneSet.is_const_of_deriv_eq_zero (convex_halfSpace_im_gt 0).isPreconnected
    (fun z hz ↦ (hF z hz).differentiableAt.differentiableWithinAt) (fun z hz ↦ (hF z hz).deriv)
    τ.im_pos τ'.im_pos

variable {M : ℕ}

lemma w355638 (n : ℤ) :
    Matrix.SpecialLinearGroup.mapGL ℝ (ModularGroup.T ^ n) =
      Matrix.GeneralLinearGroup.upperRightHom (n : ℝ) := by
  rw [Units.ext_iff, Matrix.SpecialLinearGroup.mapGL_coe_matrix,
    Matrix.SpecialLinearGroup.map_apply_coe, RingHom.mapMatrix_apply, ModularGroup.coe_T_zpow]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

lemma w808744 :
    (1 : ℝ) ∈ (Gamma0 M : Subgroup (GL (Fin 2) ℝ)).strictPeriods := by
  rw [Subgroup.mem_strictPeriods_iff]
  refine ⟨ModularGroup.T, Gamma0_mem.mpr (by simp [ModularGroup.T]), ?_⟩
  simpa using w355638 1

lemma w454193 (σ : SL(2, ℤ)) :
    (M : ℝ) ∈ (ConjAct.toConjAct (Matrix.SpecialLinearGroup.mapGL ℝ σ)⁻¹ •
      (Gamma0 M : Subgroup (GL (Fin 2) ℝ))).strictPeriods := by
  rw [Subgroup.mem_strictPeriods_iff, map_inv, Subgroup.mem_inv_pointwise_smul_iff,
    ConjAct.toConjAct_smul]
  have hT : ModularGroup.T ^ (M : ℤ) ∈ CongruenceSubgroup.Gamma M := by
    simpa using ModularGroup_T_pow_mem_Gamma (M : ℤ) M dvd_rfl
  have hc := (Gamma_normal M).conj_mem _ hT σ
  refine ⟨σ * ModularGroup.T ^ (M : ℤ) * σ⁻¹, Gamma0_mem.mpr (Gamma_mem.mp hc).2.2.1, ?_⟩
  rw [map_mul, map_mul, map_inv, w355638]
  push_cast
  rfl

lemma v925346 (f : CuspForm (Gamma0 M) 2) {a : ℕ → ℤ} (ha : w669086 f a) : (a 0 : ℂ) = 0 := by
  rw [← ha 0]
  exact CuspFormClass.qExpansion_coeff_zero f one_pos w808744

variable [NeZero M]

lemma w767161 (f : CuspForm (Gamma0 M) 2) {a : ℕ → ℤ} (ha : w669086 f a) (τ : ℍ) :
    HasSum (fun n ↦ (a n : ℂ) * Periodic.qParam 1 τ ^ n) (f τ) := by
  have := ModularForm.hasSum_qExpansion (f := f) one_pos w808744 τ
  have e : (fun n ↦ (a n : ℂ) * Periodic.qParam 1 τ ^ n) =
      fun n ↦ (qExpansion 1 f).coeff n * Periodic.qParam 1 τ ^ n := by
    funext n
    rw [ha n]
  rw [e]
  exact this

theorem w341733 (f : CuspForm (Gamma0 M) 2) {a : ℕ → ℤ} (ha : w669086 f a)
    (σ : SL(2, ℤ)) (τ : ℍ) :
    HasDerivAt (fun z : ℂ ↦ w924160 a (σ • ofComplex z))
      (2 * π * Complex.I * ((f : ℍ → ℂ) ∣[(2 : ℤ)] σ) τ) τ := by
  have hc := v084711 one_pos (fun τ ↦ (w767161 f ha τ).summable)
  have hD := w783597 one_pos (v925346 f ha) hc
    (z := ((σ • τ : ℍ) : ℂ)) (σ • τ).im_pos
  have w460799 : (Matrix.SpecialLinearGroup.mapGL ℝ σ).val.det = 1 := by
    rw [← Matrix.GeneralLinearGroup.val_det_apply, Matrix.SpecialLinearGroup.det_mapGL,
      Units.val_one]
  have w114136 := (hasStrictDerivAt_smul (w460799 ▸ one_pos) τ).hasDerivAt
  have key := HasDerivAt.comp_of_eq (hh₂ := hD) (hh := w114136) (hy := by rw [ofComplex_apply]; rfl)
  rw [(w767161 f ha _).tsum_eq] at key
  refine key.congr_deriv ?_
  rw [ModularForm.SL_slash_apply]
  have hden : denom (Matrix.SpecialLinearGroup.mapGL ℝ σ) τ ≠ 0 := denom_ne_zero _ τ
  rw [w460799, Complex.ofReal_one, zpow_neg, zpow_ofNat]
  field_simp
  rfl

theorem w478764 (f : CuspForm (Gamma0 M) 2) {a : ℕ → ℤ} (ha : w669086 f a) {γ : SL(2, ℤ)}
    (hγ : γ ∈ Gamma0 M) (τ τ' : ℍ) :
    w924160 a (γ • τ) - w924160 a τ = w924160 a (γ • τ') - w924160 a τ' := by
  have hinv : ((f : ℍ → ℂ) ∣[(2 : ℤ)] γ) = f := by
    rw [ModularForm.SL_slash]
    exact SlashInvariantFormClass.slash_action_eq f _ (Subgroup.mem_map_of_mem _ hγ)
  have w313712 : ((f : ℍ → ℂ) ∣[(2 : ℤ)] (1 : SL(2, ℤ))) = f := SlashAction.slash_one _ _
  have key := w605795
    (F := fun z ↦ w924160 a (γ • ofComplex z) - w924160 a ((1 : SL(2, ℤ)) • ofComplex z))
    (fun z hz ↦ ?_) τ τ'
  · simpa only [ofComplex_apply, one_smul] using key
  · have h := (w341733 f ha γ ⟨z, hz⟩).sub
      (w341733 f ha 1 ⟨z, hz⟩)
    rw [hinv, w313712, sub_self] at h
    exact h

theorem w205151 (f : CuspForm (Gamma0 M) 2) {a : ℕ → ℤ} (ha : w669086 f a)
    (σ : SL(2, ℤ)) : ∃ l : ℂ, Tendsto (fun τ : ℍ ↦ w924160 a (σ • τ)) atImInfty (𝓝 l) := by
  have hh : (0 : ℝ) < M := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne M))
  have hmem := w454193 (M := M) σ
  let F := CuspForm.translate f (Matrix.SpecialLinearGroup.mapGL ℝ σ)
  have : Fact (IsCusp OnePoint.infty (ConjAct.toConjAct
      (Matrix.SpecialLinearGroup.mapGL ℝ σ)⁻¹ • (Gamma0 M : Subgroup (GL (Fin 2) ℝ)))) :=
    ⟨Subgroup.isCusp_of_mem_strictPeriods hh hmem⟩
  set b : ℕ → ℂ := fun n ↦ (qExpansion (M : ℝ) F).coeff n with w749989
  have w055743 : b 0 = 0 := CuspFormClass.qExpansion_coeff_zero F hh hmem
  have hsum : ∀ τ : ℍ,
      HasSum (fun n ↦ b n * Periodic.qParam M τ ^ n) (((f : ℍ → ℂ) ∣[(2 : ℤ)] σ) τ) :=
    fun τ ↦ ModularForm.hasSum_qExpansion (f := F) hh hmem τ
  have hb := v084711 hh (fun τ ↦ (hsum τ).summable)
  set K : ℂ → ℂ := fun z ↦
    w924160 a (σ • ofComplex z) - M * ∑' n : ℕ, b n / n * Periodic.qParam M z ^ n with w347109
  have hK : ∀ z : ℂ, 0 < z.im → HasDerivAt K 0 z := by
    intro z hz
    have h1 := w341733 f ha σ ⟨z, hz⟩
    have h2 := (w783597 hh w055743 hb hz).const_mul (M : ℂ)
    rw [(hsum ⟨z, hz⟩).tsum_eq] at h2
    convert h1.sub h2 using 1
    have hM : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
    rw [Complex.ofReal_natCast]
    field_simp
    ring
  have hQ := (w543857 hb 0
    (Metric.mem_ball_self one_pos)).continuousAt
  have w307765 : (∑' n : ℕ, b n / n * (0 : ℂ) ^ n) = 0 := by
    rw [tsum_eq_single 0 (fun n hn ↦ by simp [hn])]
    simp
  refine ⟨K (I : ℍ), ?_⟩
  have hlim := ((hQ.tendsto.comp (qParam_tendsto_atImInfty hh)).const_mul (M : ℂ)).const_add
    (K (I : ℍ))
  rw [w307765, mul_zero, add_zero] at hlim
  refine hlim.congr (fun τ ↦ ?_)
  have := w605795 hK τ I
  simp only [w347109, ofComplex_apply] at this
  simp only [Function.comp_apply, w347109, ofComplex_apply]
  rw [← this]
  ring

end w387988.w179665

namespace w387988

open w179665

theorem w819002 : w179665 := by
  intro M f a hM ha
  have : NeZero M := ⟨by omega⟩
  have hc := v084711 one_pos (fun τ ↦ (w767161 f ha τ).summable)
  exact ⟨w543857 (c := fun n ↦ (a n : ℂ)) hc,
    fun σ τ ↦ w341733 f ha σ τ, fun γ hγ τ τ' ↦ w478764 f ha hγ τ τ',
    fun σ ↦ w205151 f ha σ⟩

end w387988
