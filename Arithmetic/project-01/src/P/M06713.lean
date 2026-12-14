import P.M98322

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexOrder

namespace w439130.w772194.v795747.w311076

open w439130.w772194 w439130.w772194.v795747

variable {N n : ℕ}

private lemma w584610 (v : v506607 N) : 0 ≤ w142498 v := Finset.sum_nonneg fun i _ => by positivity

private lemma w124187 (c : ℂ) (v : v506607 N) : w142498 (c • v) = ‖c‖ ^ 2 * w142498 v := by
  simp only [w142498, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, Finset.mul_sum]

private lemma w347016 (y : v506607 N) : star y ⬝ᵥ y = (w142498 y : ℂ) := by
  simp only [dotProduct, Pi.star_apply, w142498, Complex.ofReal_sum, Complex.ofReal_pow]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.star_def, Complex.conj_mul']

private lemma w584023 {y : v506607 N} (hy : y ≠ 0) : 0 < w142498 y := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hy
  exact lt_of_lt_of_le (pow_pos (norm_pos_iff.2 hi) 2)
    (Finset.single_le_sum (f := fun i => ‖y i‖ ^ 2) (fun j _ => by positivity) (Finset.mem_univ i))

private lemma w612437 (u : v506607 N) : ‖u‖ ^ 2 ≤ w142498 u := by
  have h : ‖u‖ ≤ Real.sqrt (w142498 u) := (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i =>
    (le_abs_self _).trans (Real.abs_le_sqrt (Finset.single_le_sum (f := fun i => ‖u i‖ ^ 2)
      (fun j _ => by positivity) (Finset.mem_univ i)))
  calc ‖u‖ ^ 2 ≤ Real.sqrt (w142498 u) ^ 2 := by gcongr
    _ = w142498 u := Real.sq_sqrt (w584610 u)

private lemma w697536 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (f : E → ℝ) (y v : E) :
    |w292380 f y v| ≤ ‖fderiv ℝ (fderiv ℝ f) y‖ * ‖v‖ ^ 2 / 2 := by
  have h1 := (fderiv ℝ (fderiv ℝ f) y).le_opNorm₂ v v
  have h2 := (fderiv ℝ (fderiv ℝ f) y).le_opNorm₂ (I • v) (I • v)
  rw [norm_smul, Complex.norm_I, one_mul] at h2
  rw [Real.norm_eq_abs] at h1 h2
  have h3 := abs_add_le (fderiv ℝ (fderiv ℝ f) y v v) (fderiv ℝ (fderiv ℝ f) y (I • v) (I • v))
  unfold w292380
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
  nlinarith

private lemma w310372 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {f g : E → ℝ} {y : E}
    (h : f =ᶠ[𝓝 y] g) (v : E) : w292380 f y v = w292380 g y v := by
  unfold w292380
  rw [h.fderiv.fderiv_eq]

private lemma w084237 {φ : v506607 N → ℝ} (hφ : v935088 φ) {y : v506607 N} (hy : y ≠ 0) :
    ContDiffAt ℝ 2 φ y :=
  (hφ.1.contDiffAt (isOpen_compl_singleton.mem_nhds hy)).of_le (by simp)

private lemma w625363 (hL : w566298) {φ : v506607 N → ℝ} (hφ : v935088 φ) {y : v506607 N} (hy : y ≠ 0)
    (V : v506607 N) (a : ℂ) : w292380 φ y (V + a • y) = w292380 φ y V := by
  let g : ℂ × v506607 N → v506607 N := fun p => (1 + p.1) • p.2
  have hg : HasFDerivAt g ((1 + (0 : ℂ)) • ContinuousLinearMap.snd ℂ ℂ (v506607 N) +
      (ContinuousLinearMap.fst ℂ ℂ (v506607 N)).smulRight y) ((0 : ℂ), y) :=
    ((hasFDerivAt_const (1 : ℂ) ((0 : ℂ), y)).add hasFDerivAt_fst).smul hasFDerivAt_snd |>.congr_fderiv
      (by ext <;> simp)
  have hga : AnalyticAt ℂ g ((0 : ℂ), y) := (analyticAt_const.add analyticAt_fst).smul analyticAt_snd
  have heq : φ ∘ g =ᶠ[𝓝 ((0 : ℂ), y)] φ ∘ Prod.snd := by
    have hc : Continuous fun p : ℂ × v506607 N => 1 + p.1 := by fun_prop
    filter_upwards [hc.continuousAt.eventually_ne (by simp : (1 : ℂ) + ((0 : ℂ), y).1 ≠ 0)] with p hp
    exact hφ.2 _ _ hp
  have hgy : g ((0 : ℂ), y) = y := by simp [g]
  have h1 := hL.2.1 (ℂ × v506607 N) (v506607 N) φ g ((0 : ℂ), y) (a, V) (by rw [hgy]; exact w084237 hφ hy) hga
  have h2 := hL.2.1 (ℂ × v506607 N) (v506607 N) φ Prod.snd ((0 : ℂ), y) (a, V) (w084237 hφ hy)
    analyticAt_snd
  rw [w310372 heq, h2, hg.fderiv, hgy] at h1
  simpa [fderiv_snd] using h1.symm

private lemma w269299 (hL : w566298) {φ : v506607 N → ℝ} (hφ : v935088 φ) {y : v506607 N} (hy : y ≠ 0)
    {c : ℂ} (hc : c ≠ 0) (V : v506607 N) : w292380 φ (c • y) (c • V) = w292380 φ y V := by
  have hcomp : φ ∘ (fun z : v506607 N => c • z) = φ := funext fun z => hφ.2 c z hc
  have hd : HasFDerivAt (fun z : v506607 N => c • z) (c • ContinuousLinearMap.id ℂ (v506607 N)) y :=
    (hasFDerivAt_id y).const_smul c
  have h := hL.2.1 (v506607 N) (v506607 N) φ (fun z => c • z) y V
    (w084237 hφ (smul_ne_zero hc hy)) (by fun_prop)
  rw [hcomp, hd.fderiv] at h
  simpa using h.symm

private lemma w194675 {M : Matrix (Fin N) (Fin N) ℂ} (hM : M.IsHermitian) {y : v506607 N}
    (w967500 : M.mulVec y = 0) (V : v506607 N) (a : ℂ) : w098123 M (V + a • y) = w098123 M V := by
  have h1 : Matrix.vecMul (star y) M = 0 := by
    have := congrArg star w967500
    rwa [Matrix.star_mulVec, hM.eq, star_zero] at this
  unfold w098123
  rw [Matrix.mulVec_add, Matrix.mulVec_smul, w967500, smul_zero, add_zero, star_add, add_dotProduct, star_smul,
    smul_dotProduct, Matrix.dotProduct_mulVec (star y) M V, h1, zero_dotProduct, smul_zero, add_zero]

private lemma w522873 (M : Matrix (Fin N) (Fin N) ℂ) (c : ℂ) (V : v506607 N) :
    w098123 M (c • V) = ‖c‖ ^ 2 * w098123 M V := by
  unfold w098123
  rw [Matrix.mulVec_smul, star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc,
    Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.re_ofReal_mul]

private lemma w214614 (M : Matrix (Fin N) (Fin N) ℂ) (r : ℝ) (V : v506607 N) :
    w098123 (r • M) V = r * w098123 M V := by
  unfold w098123
  rw [Matrix.smul_mulVec, dotProduct_smul, Complex.real_smul, Complex.re_ofReal_mul]

private lemma w047941 (C : w109341 N n) {y : v506607 N} (hy : y ∈ C.w715738) {c : ℂ} (hc : c ≠ 0)
    (V : v506607 N) : w098123 (Matrix.of (C.w290733 (c • y))) (c • V) = w098123 (Matrix.of (C.w290733 y)) V := by
  rw [w522873, (C.w228863.2.1 y hy).2.2 c hc]
  change _ = w098123 ((‖c‖ ^ 2 : ℝ) • Matrix.of (C.w290733 (c • y))) V
  rw [w214614]

private lemma w973673 (M : Matrix (Fin N) (Fin N) ℂ) (u : v506607 N) :
    |w098123 M u| ≤ (∑ i, ∑ j, ‖M i j‖) * w142498 u := by
  have hs : 0 ≤ ∑ i, ∑ j, ‖M i j‖ := Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => norm_nonneg _
  calc |w098123 M u| ≤ ‖star u ⬝ᵥ M.mulVec u‖ := Complex.abs_re_le_norm _
    _ ≤ ∑ i, ∑ j, ‖M i j‖ * ‖u‖ ^ 2 := by
        simp only [dotProduct, Matrix.mulVec, Pi.star_apply]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
        rw [norm_mul, norm_star]
        refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (norm_nonneg _)).trans ?_
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun j _ => ?_
        rw [norm_mul]
        have h1 := norm_le_pi_norm u i
        have h2 := norm_le_pi_norm u j
        have h3 : ‖u i‖ * ‖u j‖ ≤ ‖u‖ ^ 2 := by
          rw [sq]; exact mul_le_mul h1 h2 (norm_nonneg _) (norm_nonneg _)
        nlinarith [norm_nonneg (u i), norm_nonneg (u j), norm_nonneg (M i j)]
    _ = (∑ i, ∑ j, ‖M i j‖) * ‖u‖ ^ 2 := by simp only [Finset.sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left (w612437 u) hs

theorem w563032 (hL : w566298) (w501723 : w915377) (C : w109341 N n) (δ : ℝ) {φ : v506607 N → ℝ}
    (hφ : v935088 φ) {y : v506607 N} (hy : y ∈ C.w715738) (V : v506607 N) {c : ℂ} (hc : c ≠ 0) (a : ℂ) :
    C.v489398 δ φ (c • y) (c • V + a • y) = C.v489398 δ φ y V := by
  have hy0 : y ≠ 0 := hy.1
  have w814983 : c • V + a • y = c • (V + (a / c) • y) := by
    rw [smul_add, smul_smul, mul_div_cancel₀ a hc]
  have hK := C.w228863.2.1 y hy
  unfold w109341.v489398
  rw [(((w501723 N 0).2 y hy0).2 V).2.2.2 c a hc, w814983, w047941 C hy hc, w194675 hK.1.1 hK.2.1,
    w269299 hL hφ hy0 hc, w625363 hL hφ hy0]

private lemma w880048 (hL : w566298) (w501723 : w915377) (w740395 : w889430) (C : w109341 N n)
    {φ : v506607 N → ℝ} (hφ : v935088 φ) {y : v506607 N} (hy : y ∈ C.w715738) (V : v506607 N) :
    ∃ y₀ ∈ {x ∈ C.w715738 | w142498 x = 1}, ∃ u : v506607 N, w142498 u = w189011 y V ∧ φ y = φ y₀ ∧
      w098123 (Matrix.of (C.w290733 y)) V = w098123 (Matrix.of (C.w290733 y₀)) u ∧ w292380 φ y V = w292380 φ y₀ u := by
  have hy0 : y ≠ 0 := hy.1
  have hpos := w584023 hy0
  obtain ⟨r, w967578, w367731⟩ : ∃ r : ℝ, 0 < r ∧ r ^ 2 = w142498 y :=
    ⟨Real.sqrt (w142498 y), Real.sqrt_pos.2 hpos, Real.sq_sqrt hpos.le⟩
  have hrc : (r : ℂ) ≠ 0 := by exact_mod_cast w967578.ne'
  have w784529 : (r : ℂ)⁻¹ ≠ 0 := inv_ne_zero hrc
  have hnc : (w142498 y : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
  set y₀ := (r : ℂ)⁻¹ • y with w905624
  have w315725 : y = (r : ℂ) • y₀ := by rw [w905624, smul_smul, mul_inv_cancel₀ hrc, one_smul]
  set t : ℂ := (star y ⬝ᵥ V) / (w142498 y : ℂ)
  set W := V - t • y with w591657
  have hW : star y ⬝ᵥ W = 0 := by
    rw [w591657, dotProduct_sub, dotProduct_smul, w347016, smul_eq_mul, div_mul_cancel₀ _ hnc, sub_self]
  have hVW : V = W + t • y := by rw [w591657, sub_add_cancel]
  have w687821 : w189011 y V = w142498 W / w142498 y := by
    have h := (((w501723 N 0).2 y hy0).2 W).2.2.2 1 t one_ne_zero
    rw [one_smul, one_smul, ← hVW] at h
    rw [h]; unfold w189011; rw [hW, norm_zero]; field_simp; ring
  have hy₀ : y₀ ∈ C.w715738 := (((w740395 N n C.toPair.toCone).2.2 y hy).1 _ w784529).1
  have hK := C.w228863.2.1 y hy
  have hWr : W = (r : ℂ) • ((r : ℂ)⁻¹ • W) := by rw [smul_smul, mul_inv_cancel₀ hrc, one_smul]
  have hnr : ‖(r : ℂ)⁻¹‖ ^ 2 = (r ^ 2)⁻¹ := by
    rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg w967578.le, inv_pow]
  refine ⟨y₀, ⟨hy₀, ?_⟩, (r : ℂ)⁻¹ • W, ?_, (hφ.2 _ y w784529).symm, ?_, ?_⟩
  · rw [w905624, w124187, hnr, w367731, inv_mul_cancel₀ hpos.ne']
  · rw [w124187, hnr, w367731, w687821, div_eq_inv_mul]
  · rw [hVW, w194675 hK.1.1 hK.2.1 W t]
    conv_lhs => rw [hWr, w315725]
    exact w047941 C hy₀ hrc _
  · rw [hVW, w625363 hL hφ hy0 W t]
    conv_lhs => rw [hWr, w315725]
    exact w269299 hL hφ hy₀.1 hrc _

theorem v983619 (hL : w566298) (w501723 : w915377) (w740395 : w889430) (C : w109341 N n)
    {φ : v506607 N → ℝ} (hφ : v935088 φ) : ∃ b, ∀ y ∈ C.w715738, |φ y| ≤ b ∧ ∀ V,
      |w098123 (Matrix.of (C.w290733 y)) V| ≤ b * w189011 y V ∧ |w292380 φ y V| ≤ b * w189011 y V := by
  set S := {y ∈ C.w715738 | w142498 y = 1}
  have hS : IsCompact S := (w740395 N n C.toPair.toCone).1
  have hS0 : S ⊆ {0}ᶜ := fun y hy => hy.1.1
  obtain ⟨b₁, hb₁⟩ := hS.exists_bound_of_continuousOn (hφ.1.continuousOn.mono hS0)
  have hφ2 : ContDiffOn ℝ 2 φ {0}ᶜ := hφ.1.of_le (by simp)
  have hD : ContinuousOn (fun y => fderiv ℝ (fderiv ℝ φ) y) {0}ᶜ :=
    ((contDiffOn_succ_iff_fderiv_of_isOpen isOpen_compl_singleton).1 hφ2).2.2.continuousOn_fderiv_of_isOpen
      isOpen_compl_singleton le_rfl
  obtain ⟨b₂, hb₂⟩ := hS.exists_bound_of_continuousOn (hD.mono hS0)
  have hKc : ContinuousOn C.w290733 S := C.w228863.1.mono fun y hy => hy.1
  have hK : ContinuousOn (fun y => ∑ i, ∑ j, ‖C.w290733 y i j‖) S :=
    continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ =>
      ((continuous_apply j).comp_continuousOn ((continuous_apply i).comp_continuousOn hKc)).norm
  obtain ⟨b₃, w877967⟩ := hS.exists_bound_of_continuousOn hK
  refine ⟨max b₁ (max (b₂ / 2) b₃), fun y hy => ⟨?_, fun V => ?_⟩⟩
  · obtain ⟨y₀, hy₀, u, -, w162481, -, -⟩ := w880048 hL w501723 w740395 C hφ hy 0
    rw [w162481, ← Real.norm_eq_abs]
    exact (hb₁ y₀ hy₀).trans (le_max_left _ _)
  · obtain ⟨y₀, hy₀, u, hu, -, hq, hl⟩ := w880048 hL w501723 w740395 C hφ hy V
    have hf : 0 ≤ w189011 y V := hu ▸ w584610 u
    have w137526 : ∑ i, ∑ j, ‖C.w290733 y₀ i j‖ ≤ b₃ := (le_abs_self _).trans (Real.norm_eq_abs _ ▸ w877967 y₀ hy₀)
    have w611302 := hb₂ y₀ hy₀
    have hsq := w612437 u
    rw [← hu] at hf ⊢
    refine ⟨?_, ?_⟩
    · rw [hq]
      calc |w098123 (Matrix.of (C.w290733 y₀)) u| ≤ (∑ i, ∑ j, ‖C.w290733 y₀ i j‖) * w142498 u := w973673 _ _
        _ ≤ b₃ * w142498 u := mul_le_mul_of_nonneg_right w137526 hf
        _ ≤ _ := mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) hf
    · rw [hl]
      calc |w292380 φ y₀ u| ≤ ‖fderiv ℝ (fderiv ℝ φ) y₀‖ * ‖u‖ ^ 2 / 2 := w697536 _ _ _
        _ ≤ b₂ / 2 * w142498 u := by
            have := mul_le_mul w611302 hsq (sq_nonneg _) ((norm_nonneg _).trans w611302)
            linarith
        _ ≤ _ := mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) hf

end w439130.w772194.v795747.w311076
