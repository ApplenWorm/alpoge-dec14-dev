import P.M98322

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexOrder

namespace w439130.w772194.v795747

private def w439823 (w s : ℝ) : ℝ := w * Real.log (1 + Real.exp (s / w))

private def w746630 (w s : ℝ) : ℝ := Real.exp (s / w) / (1 + Real.exp (s / w))

private lemma w242339 (w : ℝ) : ContDiff ℝ ∞ (w439823 w) :=
  contDiff_const.mul ((contDiff_const.add (contDiff_id.div_const w).exp).log fun s => by positivity)

private lemma w909840 (w s : ℝ) :
    HasDerivAt (fun s => Real.exp (s / w)) (Real.exp (s / w) * (1 / w)) s :=
  ((hasDerivAt_id s).div_const w).exp

private lemma w523705 {w : ℝ} (hw : w ≠ 0) : deriv (w439823 w) = w746630 w := by
  funext s
  have h := (((w909840 w s).const_add 1).log (by positivity)).const_mul w
  rw [show w439823 w = fun s => w * Real.log (1 + Real.exp (s / w)) from rfl, h.deriv, w746630]
  field_simp

private lemma w681924 {w : ℝ} (hw : w ≠ 0) (s : ℝ) :
    deriv (w746630 w) s = w746630 w s * (1 - w746630 w s) / w := by
  have h := (w909840 w s).div ((w909840 w s).const_add 1) (by positivity)
  have h' : HasDerivAt (fun s => Real.exp (s / w) / (1 + Real.exp (s / w)))
      ((Real.exp (s / w) * (1 / w) * (1 + Real.exp (s / w)) - Real.exp (s / w) * (Real.exp (s / w) * (1 / w))) /
        (1 + Real.exp (s / w)) ^ 2) s := h
  rw [show w746630 w = fun s => Real.exp (s / w) / (1 + Real.exp (s / w)) from rfl,
    h'.deriv]
  have : (0 : ℝ) < 1 + Real.exp (s / w) := by positivity
  field_simp

private lemma w824165 (w s : ℝ) : 0 < w746630 w s := by
  unfold w746630; positivity

private lemma w533792 (w s : ℝ) : w746630 w s < 1 := by
  unfold w746630
  rw [div_lt_one (by positivity)]
  linarith

private lemma w204315 {w : ℝ} (hw : 0 ≤ w) (s : ℝ) : 0 ≤ w439823 w s :=
  mul_nonneg hw (Real.log_nonneg (by linarith [Real.exp_pos (s / w)]))

private lemma w679393 {w : ℝ} (hw : 0 < w) (s : ℝ) : s - w439823 w s ≤ 0 := by
  unfold w439823
  have h : s / w ≤ Real.log (1 + Real.exp (s / w)) := by
    have := Real.log_le_log (Real.exp_pos (s / w)) (by linarith : Real.exp (s / w) ≤ 1 + Real.exp (s / w))
    rwa [Real.log_exp] at this
  have := mul_le_mul_of_nonneg_left h hw.le
  rw [mul_div_cancel₀ s hw.ne'] at this
  linarith

private lemma w060850 {w s : ℝ} (hw : 0 < w) (h : w746630 w s ≤ 1 / 2) :
    w439823 w s ≤ w * Real.log 2 := by
  unfold w746630 at h
  unfold w439823
  have hp : (0 : ℝ) < 1 + Real.exp (s / w) := by positivity
  rw [div_le_iff₀ hp] at h
  exact mul_le_mul_of_nonneg_left (Real.log_le_log hp (by linarith)) hw.le

private lemma w730457 {w s : ℝ} (h : 1 / 2 ≤ w746630 w s) : 1 ≤ Real.exp (s / w) := by
  unfold w746630 at h
  have hp : (0 : ℝ) < 1 + Real.exp (s / w) := by positivity
  rw [le_div_iff₀ hp] at h
  linarith

private lemma w317784 {w s : ℝ} (hw : 0 < w) (h : 1 / 2 ≤ w746630 w s) : 0 ≤ s := by
  have h1 := w730457 h
  have h2 : 0 ≤ s / w := by
    have := Real.log_nonneg h1
    rwa [Real.log_exp] at this
  have := mul_nonneg hw.le h2
  rwa [mul_div_cancel₀ s hw.ne'] at this

private lemma w489175 {w s : ℝ} (hw : 0 < w) (h : 1 / 2 ≤ w746630 w s) :
    -(w * Real.log 2) ≤ s - w439823 w s := by
  have h1 := w730457 h
  unfold w439823
  have h2 : Real.log (1 + Real.exp (s / w)) ≤ Real.log 2 + s / w := by
    have h3 : Real.log (2 * Real.exp (s / w)) = Real.log 2 + s / w := by
      rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp]
    rw [← h3]
    exact Real.log_le_log (by positivity) (by linarith)
  have := mul_le_mul_of_nonneg_left h2 hw.le
  rw [mul_add, mul_div_cancel₀ s hw.ne'] at this
  linarith

private lemma w766016 {w s ε : ℝ} (hw : 0 < w) (hε : 0 < ε) (h₁ : ε < w746630 w s)
    (h₂ : w746630 w s < 1 - ε) : |s| < w * Real.log (1 / ε) := by
  unfold w746630 at h₁ h₂
  set e := Real.exp (s / w) with he
  have he0 : 0 < e := Real.exp_pos _
  have hp : (0 : ℝ) < 1 + e := by positivity
  rw [lt_div_iff₀ hp] at h₁
  rw [div_lt_iff₀ hp] at h₂
  have w316566 : ε < 1 / 2 := by nlinarith
  have w974735 : e < 1 / ε := by rw [lt_div_iff₀ hε]; nlinarith
  have hlo : ε < e := by nlinarith
  have hs : s = w * Real.log e := by rw [he, Real.log_exp, mul_div_cancel₀ s hw.ne']
  have w831488 : Real.log e < Real.log (1 / ε) := Real.log_lt_log he0 w974735
  have hL2 : -Real.log (1 / ε) < Real.log e := by
    rw [one_div, Real.log_inv, neg_neg]; exact Real.log_lt_log hε hlo
  rw [hs, abs_lt]
  constructor <;> nlinarith

private lemma w265263 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {f h : E → ℝ} {y : E}
    (hf : ContDiffAt ℝ 2 f y) (hh : ContDiffAt ℝ 2 h y) :
    fderiv ℝ (fderiv ℝ (f - h)) y = fderiv ℝ (fderiv ℝ f) y - fderiv ℝ (fderiv ℝ h) y := by
  have w000881 : fderiv ℝ (f - h) =ᶠ[𝓝 y] fderiv ℝ f - fderiv ℝ h := by
    filter_upwards [hf.eventually (by simp), hh.eventually (by simp)] with z hfz w827268
    exact fderiv_sub (hfz.differentiableAt (by norm_num)) (w827268.differentiableAt (by norm_num))
  rw [w000881.fderiv_eq]
  exact fderiv_sub ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero)
    ((hh.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero)

private lemma w109092 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {f h : E → ℝ} {y : E}
    (hf : ContDiffAt ℝ 2 f y) (hh : ContDiffAt ℝ 2 h y) :
    fderiv ℝ (fderiv ℝ (f + h)) y = fderiv ℝ (fderiv ℝ f) y + fderiv ℝ (fderiv ℝ h) y := by
  have w000881 : fderiv ℝ (f + h) =ᶠ[𝓝 y] fderiv ℝ f + fderiv ℝ h := by
    filter_upwards [hf.eventually (by simp), hh.eventually (by simp)] with z hfz w827268
    exact fderiv_add (hfz.differentiableAt (by norm_num)) (w827268.differentiableAt (by norm_num))
  rw [w000881.fderiv_eq]
  exact fderiv_add ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero)
    ((hh.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero)

private lemma w814997 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {f h : E → ℝ} {y : E}
    (hf : ContDiffAt ℝ 2 f y) (hh : ContDiffAt ℝ 2 h y) (v : E) :
    w292380 (f - h) y v = w292380 f y v - w292380 h y v := by
  simp only [w292380, w265263 hf hh]
  simp only [FunLike.coe_sub, Pi.sub_apply]
  ring

private lemma w931118 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {f h : E → ℝ} {y : E}
    (hf : ContDiffAt ℝ 2 f y) (hh : ContDiffAt ℝ 2 h y) (v : E) :
    w292380 (f + h) y v = w292380 f y v + w292380 h y v := by
  simp only [w292380, w109092 hf hh]
  simp only [FunLike.coe_add, Pi.add_apply]
  ring

private lemma w533031 {N : ℕ} {t : v506607 N → ℝ} (ht : ContDiffOn ℝ ∞ t {0}ᶜ)
    {v : v506607 N → v506607 N} (w573381 : Continuous v) :
    ContinuousOn (fun y => ‖v809484 (fun z => (t z : ℂ)) y (v y)‖ ^ 2) {0}ᶜ := by
  have hT : ContDiffOn ℝ ∞ (fun z => (t z : ℂ)) {0}ᶜ := ofRealCLM.contDiff.comp_contDiffOn ht
  have hD := hT.continuousOn_fderiv_of_isOpen isOpen_compl_singleton (by simp)
  have h1 := hD.clm_apply w573381.continuousOn
  have h2 := hD.clm_apply (w573381.const_smul I).continuousOn
  simp only [v809484]
  exact ((h1.sub (continuousOn_const.mul h2)).div_const 2).norm.pow 2

private lemma w086785 {N : ℕ} : Continuous (w142498 : v506607 N → ℝ) :=
  continuous_finsetSum _ fun i _ => (continuous_apply i).norm.pow 2

private lemma w498766 {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {t : E → ℝ} {y : E}
    (ht : DifferentiableAt ℝ t y) {s : Set E} {V : E} (hV : V ∈ Submodule.span ℂ s)
    (w713276 : fderiv ℝ t y V ≠ 0) : ∃ v ∈ s, v809484 (fun z => (t z : ℂ)) y v ≠ 0 := by
  set D := fderiv ℝ t y with hD
  have hd : fderiv ℝ (fun z => (t z : ℂ)) y = ofRealCLM.comp D :=
    (ofRealCLM.hasFDerivAt.comp y ht.hasFDerivAt).fderiv
  have w450383 : ∀ v, v809484 (fun z => (t z : ℂ)) y v = ((D v : ℂ) - I * (D (I • v) : ℂ)) / 2 := by
    intro v; simp only [v809484, hd, ContinuousLinearMap.comp_apply, ofRealCLM_apply]
  have w239453 : ∀ (c : ℂ) (v : E), c • v = c.re • v + c.im • (I • v) := by
    intro c v
    conv_lhs => rw [← Complex.re_add_im c]
    rw [add_smul, mul_smul, Complex.coe_smul, Complex.coe_smul]
  let W : Submodule ℂ E :=
    { carrier := {v | D v = 0 ∧ D (I • v) = 0}
      add_mem' := fun {a b} ha hb => by
        simp only [mem_ofPred_eq, map_add, smul_add, ha.1, hb.1, ha.2, hb.2, add_zero, and_self]
      zero_mem' := by simp
      smul_mem' := fun c v w573381 => by
        have w743437 : I • I • v = -v := by rw [smul_smul, I_mul_I, neg_one_smul]
        refine ⟨?_, ?_⟩
        · show D (c • v) = 0
          rw [w239453, map_add, map_smul D c.re v, map_smul D c.im (I • v), w573381.1, w573381.2]; simp
        · show D (I • c • v) = 0
          rw [show I • c • v = c • I • v from smul_comm I c v, w239453 c (I • v), map_add, map_smul D c.re (I • v),
            map_smul D c.im (I • I • v), w743437, map_neg, w573381.1, w573381.2]; simp }
  by_contra h
  push Not at h
  have w217322 : s ⊆ W := fun v w573381 => by
    have h0 := h v w573381
    rw [w450383] at h0
    have h1 : (D v : ℂ) - I * (D (I • v) : ℂ) = 0 := by
      rcases div_eq_zero_iff.mp h0 with h | h
      · exact h
      · norm_num at h
    have w795422 := congrArg Complex.re h1
    have w588651 := congrArg Complex.im h1
    simp at w795422 w588651
    exact ⟨w795422, w588651⟩
  exact w713276 (Submodule.span_le.mpr w217322 hV).1

private lemma w152716 {X : Type} [TopologicalSpace X] {S : Set X} (hS : IsCompact S)
    {t P : X → ℝ} (ht : ContinuousOn t S) (hP : ContinuousOn P S) (hP0 : ∀ y ∈ S, 0 ≤ P y)
    (hpos : ∀ y ∈ S, t y = 0 → 0 < P y) : ∃ τ > 0, ∃ m > 0, ∀ y ∈ S, |t y| < τ → m ≤ P y := by
  rcases S.eq_empty_or_nonempty with rfl | w713276
  · exact ⟨1, one_pos, 1, one_pos, fun y hy => absurd hy (notMem_empty y)⟩
  obtain ⟨x, hx, w159613⟩ := hS.exists_isMinOn w713276 (ht.abs.add hP)
  have hx0 : 0 < |t x| + P x := by
    rcases eq_or_ne (t x) 0 with h | h
    · rw [h, abs_zero, zero_add]; exact hpos x hx h
    · have := abs_pos.mpr h; linarith [hP0 x hx]
  refine ⟨(|t x| + P x) / 2, by positivity, (|t x| + P x) / 2, by positivity, fun y hy w722735 => ?_⟩
  have := isMinOn_iff.mp w159613 y hy
  simp only [Pi.add_apply] at this
  linarith [abs_nonneg (t y)]

private lemma w279475 {N n : ℕ} (C : Cone N n)
    (hC : ∀ y ∈ C.w715738, ∀ c : ℂ, c ≠ 0 → c • y ∈ C.w715738) {y : v506607 N} (hy : y ∈ C.w715738) :
    ∃ c : ℂ, c ≠ 0 ∧ ∃ y' ∈ {z ∈ C.w715738 | w142498 z = 1}, y = c • y' := by
  have hy0 : y ≠ 0 := hy.1
  have hpos : 0 < w142498 y := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hy0
    exact Finset.sum_pos' (fun j _ => by positivity) ⟨i, Finset.mem_univ _, pow_pos (norm_pos_iff.mpr hi) 2⟩
  set r := Real.sqrt (w142498 y) with hr
  have hr0 : 0 < r := Real.sqrt_pos.mpr hpos
  have hc : (r : ℂ) ≠ 0 := by exact_mod_cast hr0.ne'
  refine ⟨r, hc, (r : ℂ)⁻¹ • y, ⟨hC y hy _ (inv_ne_zero hc), ?_⟩, (smul_inv_smul₀ hc y).symm⟩
  have hn : ∀ i, ‖((r : ℂ)⁻¹ • y) i‖ ^ 2 = r⁻¹ ^ 2 * ‖y i‖ ^ 2 := by
    intro i
    rw [Pi.smul_apply, smul_eq_mul, norm_mul, norm_inv, Complex.norm_of_nonneg hr0.le, mul_pow]
  simp only [w142498, hn, ← Finset.mul_sum]
  change r⁻¹ ^ 2 * w142498 y = 1
  rw [inv_pow, hr, Real.sq_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']

private lemma w139547 {N : ℕ} {f h : v506607 N → ℝ} (hf : v935088 f) (hh : v935088 h) :
    v935088 (f + h) :=
  ⟨hf.1.add hh.1, fun c y hc => by simp only [Pi.add_apply, hf.2 c y hc, hh.2 c y hc]⟩

private lemma w318004 {N : ℕ} {f h : v506607 N → ℝ} (hf : v935088 f) (hh : v935088 h) :
    v935088 (f - h) :=
  ⟨hf.1.sub hh.1, fun c y hc => by simp only [Pi.sub_apply, hf.2 c y hc, hh.2 c y hc]⟩

theorem w508875 : w824856 := by
  intro w596736 w501723 w740395 w099327 w819823 w266020 N n C δ φ ψ η hn hη hφ hψ w138786
  obtain ⟨w238734, w511682⟩ := hφ
  have w606704 := w740395 N n C.toCone
  have w183632 : ∀ y ∈ C.w715738, y ≠ 0 := fun y hy => hy.1
  have hopen : IsOpen ({0}ᶜ : Set (v506607 N)) := isOpen_compl_singleton
  have h2 : (2 : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
  have w763329 : ∀ {f : v506607 N → ℝ}, v935088 f → ∀ {y : v506607 N}, y ≠ 0 → ContDiffAt ℝ 2 f y :=
    fun hf y hy => (hf.1.contDiffAt (hopen.mem_nhds hy)).of_le h2
  set S : Set (v506607 N) := {y ∈ C.w715738 | w142498 y = 1} with w677583
  have w033389 : IsCompact S := w606704.1
  have w481225 : S ⊆ C.w715738 := fun y hy => hy.1
  have hS0 : S ⊆ {0}ᶜ := fun y hy => w183632 y hy.1
  obtain ⟨ε₁, hε₁, w099521⟩ := (w266020 N n C δ hn).2.2.2 φ w238734 S w481225 w033389 (fun y hy => w511682 y hy.1)
  have w175083 := w099521.self_of_nhdsSet
  have hdc : ContinuousOn (fun y => ψ y - φ y) S :=
    (hψ.1.continuousOn.mono hS0).sub (w238734.1.continuousOn.mono hS0)
  set K : Set (v506607 N) := S ∩ (fun y => ψ y - φ y) ⁻¹' Iic (η / 2) with w423438
  have w120340 : IsCompact K :=
    w033389.of_isClosed_subset (hdc.preimage_isClosed_of_isClosed w033389.isClosed isClosed_Iic) inter_subset_left
  have w500046 : K ⊆ C.w715738 := fun y hy => hy.1.1
  obtain ⟨ε₂, hε₂, w557488⟩ := (w266020 N n C δ hn).2.2.2 ψ hψ K w500046 w120340 (fun y hy => w138786 y hy.1.1 (by
    have := hy.2
    simp only [mem_preimage, mem_Iic] at this
    linarith))
  have w652582 := w557488.self_of_nhdsSet
  set η₁ := min (ε₂ / 2) (η / 4) with w951658
  have hη₁ : 0 < η₁ := lt_min (by positivity) (by positivity)
  have w500464 : η₁ ≤ ε₂ / 2 := min_le_left _ _
  have w760260 : η₁ ≤ η / 4 := min_le_right _ _
  obtain ⟨g, w549444, w456495, w389669⟩ := w099327 N n C.toCone (ψ - φ) (w318004 hψ w238734) η₁ hη₁
  set ψ₁ := ψ + g with w190658
  have w750704 : v935088 ψ₁ := w139547 hψ w549444
  set t := φ - ψ₁ with w709570
  have w132991 : v935088 t := w318004 w238734 w750704
  have htv : ∀ z, t z = φ z - ψ z - g z := fun z => by
    simp only [w709570, w190658, Pi.sub_apply, Pi.add_apply]; ring
  obtain ⟨b₁, hb₁⟩ := (w819823 N n C δ φ w238734).2.1
  obtain ⟨b₂, hb₂⟩ := (w819823 N n C δ ψ₁ w750704).2.1
  set B := |b₁| + |b₂| with w332491
  have hB : 0 ≤ B := by positivity
  have w687821 : ∀ y ∈ C.w715738, ∀ V, 0 ≤ w189011 y V := fun y hy V => (((w501723 N 0).2 y (w183632 y hy)).2 V).2.1
  have hlt : ∀ y ∈ C.w715738, ∀ V, |w292380 φ y V - w292380 ψ₁ y V| ≤ B * w189011 y V := by
    intro y hy V
    have h1 := (hb₁ y hy).2 V
    have h2 := (hb₂ y hy).2 V
    have hf := w687821 y hy V
    calc |w292380 φ y V - w292380 ψ₁ y V| ≤ |w292380 φ y V| + |w292380 ψ₁ y V| := abs_sub _ _
      _ ≤ b₁ * w189011 y V + b₂ * w189011 y V := add_le_add h1.2.1 h2.2.1
      _ ≤ |b₁| * w189011 y V + |b₂| * w189011 y V :=
          add_le_add (mul_le_mul_of_nonneg_right (le_abs_self _) hf)
            (mul_le_mul_of_nonneg_right (le_abs_self _) hf)
      _ = B * w189011 y V := by rw [w332491]; ring
  obtain ⟨R, e, σ, -, hσ⟩ := w606704.2.1
  set w479701 : Fin R → v506607 N → v506607 N := fun i y l => MvPolynomial.eval y (σ i l) with w483853
  have w395449 : ∀ y ∈ C.w715738, ∀ i, C.v864413 y (w479701 i y) :=
    fun y hy i => (hσ y hy _).2 (Submodule.subset_span ⟨i, rfl⟩)
  have w636265 : ∀ i, Continuous (w479701 i) := fun i => continuous_pi fun l => MvPolynomial.continuous_eval _
  set P : v506607 N → ℝ := fun y => ∑ i, ‖v809484 (fun z => (t z : ℂ)) y (w479701 i y)‖ ^ 2 with w799076
  have hPc : ContinuousOn P S :=
    (continuousOn_finsetSum _ fun i _ => w533031 w132991.1 (w636265 i)).mono hS0
  have hP0 : ∀ y, 0 ≤ P y := fun y => Finset.sum_nonneg fun i _ => by positivity
  have w094430 : ∀ y ∈ S, t y = 0 → 0 < P y := by
    intro y hy w722735
    have hy0 := w183632 y hy.1
    obtain ⟨V, w778637, hV⟩ := w389669 y hy.1 (by
      simp only [Pi.sub_apply]
      linarith [htv y])
    have hfg : (ψ - φ) + g = fun z => -t z := by
      funext z; simp only [Pi.add_apply, Pi.sub_apply, htv z]; ring
    rw [hfg, show (fun z => -t z) = -t from rfl, fderiv_neg] at hV
    have hV' : fderiv ℝ t y V ≠ 0 := by
      intro h0; apply hV; simp [h0]
    have hdiff : DifferentiableAt ℝ t y := (w763329 w132991 hy0).differentiableAt (by norm_num)
    obtain ⟨v, ⟨i, rfl⟩, w573381⟩ := w498766 hdiff ((hσ y hy.1 V).1 w778637) hV'
    exact Finset.sum_pos' (fun j _ => by positivity) ⟨i, Finset.mem_univ _, pow_pos (norm_pos_iff.mpr w573381) 2⟩
  obtain ⟨τ₀, w242663, m, hm, w022361⟩ := w152716 w033389 (w132991.1.continuousOn.mono hS0) hPc
    (fun y _ => hP0 y) w094430
  obtain ⟨F, hF⟩ : ∃ F, ∀ y ∈ S, ∑ i, w189011 y (w479701 i y) ≤ F := by
    obtain ⟨F, hF⟩ := w033389.exists_bound_of_continuousOn (f := fun y => ∑ i, w142498 (w479701 i y))
      (continuous_finsetSum _ fun i _ => w086785.comp (w636265 i)).continuousOn
    refine ⟨F, fun y hy => ?_⟩
    calc ∑ i, w189011 y (w479701 i y) ≤ ∑ i, w142498 (w479701 i y) := Finset.sum_le_sum fun i _ => by
          have := (((w501723 N 0).2 y (w183632 y hy.1)).2 (w479701 i y)).2.2.1
          rwa [hy.2, div_one] at this
      _ ≤ F := le_trans (le_abs_self _) (by simpa [Real.norm_eq_abs] using hF y hy)
  set ε₃ := min ε₁ ε₂ with w357148
  have w534038 : 0 < ε₃ := lt_min hε₁ hε₂
  have w311564 : ε₃ ≤ ε₁ := min_le_left _ _
  have w280602 : ε₃ ≤ ε₂ := min_le_right _ _
  set ε := min (1 / 4) (ε₃ / (2 * (B + 1))) with w262948
  have hε : 0 < ε := lt_min (by norm_num) (by positivity)
  have w434563 : ε ≤ 1 / 4 := min_le_left _ _
  have w841213 : ε * B ≤ ε₃ / 2 := by
    have h : ε ≤ ε₃ / (2 * (B + 1)) := min_le_right _ _
    have h' : ε₃ / (2 * (B + 1)) * B ≤ ε₃ / 2 := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    exact le_trans (mul_le_mul_of_nonneg_right h hB) h'
  set L := Real.log (1 / ε) with w842274
  have hL : 0 ≤ L := Real.log_nonneg (by rw [le_div_iff₀ hε]; linarith)
  set F' := max F 0 with w499349
  have hF' : 0 ≤ F' := le_max_right _ _
  set w := min (min (ε₃ / 4) (τ₀ / (2 * (L + 1)))) (ε * m / (4 * (B * F' + 1))) with w381514
  have hw : 0 < w := lt_min (lt_min (by positivity) (by positivity)) (by positivity)
  have w793083 : w ≤ ε₃ / 4 := le_trans (min_le_left _ _) (min_le_left _ _)
  have w635425 : w * L < τ₀ := by
    have h : w ≤ τ₀ / (2 * (L + 1)) := le_trans (min_le_left _ _) (min_le_right _ _)
    have h' : w * (2 * (L + 1)) ≤ τ₀ := by rwa [le_div_iff₀ (by positivity)] at h
    linarith [mul_nonneg hw.le hL]
  have w554065 : B * F' < ε / (2 * w) * m := by
    have h : w ≤ ε * m / (4 * (B * F' + 1)) := min_le_right _ _
    have h' : w * (4 * (B * F' + 1)) ≤ ε * m := by rwa [le_div_iff₀ (by positivity)] at h
    rw [div_mul_eq_mul_div, lt_div_iff₀ (by positivity)]
    linarith [mul_nonneg (mul_nonneg hB hF') hw.le]
  have w203211 : Real.log 2 ≤ 1 := by have := Real.log_two_lt_d9; linarith
  have w225648 : w * Real.log 2 ≤ w := by simpa using mul_le_mul_of_nonneg_left w203211 hw.le
  have hκ : ContDiff ℝ ∞ (w439823 w) := w242339 w
  set χ : v506607 N → ℝ := φ - w439823 w ∘ t with w153302
  have w545813 : ∀ z, χ z = φ z - w439823 w (t z) := fun z => rfl
  have w011001 : v935088 χ := ⟨w238734.1.sub (hκ.comp_contDiffOn w132991.1), fun c y hc => by
    rw [w545813, w545813, w238734.2 c y hc, w132991.2 c y hc]⟩
  have w052155 : ∀ y, y ≠ 0 → ∀ V, w292380 χ y V = w292380 φ y V - w746630 w (t y) * (w292380 φ y V - w292380 ψ₁ y V) -
      w746630 w (t y) * (1 - w746630 w (t y)) / w * ‖v809484 (fun z => (t z : ℂ)) y V‖ ^ 2 := by
    intro y hy V
    have w690720 : ContDiffAt ℝ 2 (w439823 w) (t y) := hκ.contDiffAt.of_le h2
    have h1 : w292380 χ y V = w292380 φ y V - w292380 (w439823 w ∘ t) y V :=
      w814997 (w763329 w238734 hy) (w690720.comp y (w763329 w132991 hy)) V
    have h2' := w596736.2.2.1 (v506607 N) (w439823 w) t y V (w763329 w132991 hy) w690720
    have h3 : w292380 t y V = w292380 φ y V - w292380 ψ₁ y V := w814997 (w763329 w238734 hy) (w763329 w750704 hy) V
    rw [w523705 hw.ne', w681924 hw.ne', h3] at h2'
    rw [h1, h2']
    ring
  have w365541 : ∀ y, y ≠ 0 → ∀ V, C.v489398 δ χ y V = (1 - w746630 w (t y)) * C.v489398 δ φ y V +
      w746630 w (t y) * C.v489398 δ ψ₁ y V -
      w746630 w (t y) * (1 - w746630 w (t y)) / w * ‖v809484 (fun z => (t z : ℂ)) y V‖ ^ 2 := by
    intro y hy V
    simp only [w109341.v489398]
    rw [w052155 y hy V]
    ring
  have w214877 : ∀ y ∈ S, C.w150587 δ χ y := by
    intro y hy
    have hy0 := w183632 y hy.1
    have w740422 := w824165 w (t y)
    have w585435 := w533792 w (t y)
    set lam := w746630 w (t y) with w605702
    have hk : 0 ≤ lam * (1 - lam) / w := div_nonneg (mul_nonneg w740422.le (by linarith)) hw.le
    rcases le_or_gt lam ε with hA | hA
    · refine w175083 y hy hy.1 χ ?_ ?_
      · have := w060850 hw (s := t y) (by linarith)
        rw [w545813]
        linarith
      · intro V _
        rw [w052155 y hy0 V]
        have hf := w687821 y hy.1 V
        have hd := (abs_le.mp (hlt y hy.1 V)).1
        have hq : 0 ≤ lam * (1 - lam) / w * ‖v809484 (fun z => (t z : ℂ)) y V‖ ^ 2 := by positivity
        have h1 : lam * (B * w189011 y V) ≤ ε₁ * w189011 y V := by
          calc lam * (B * w189011 y V) ≤ ε * (B * w189011 y V) := mul_le_mul_of_nonneg_right hA (by positivity)
            _ = (ε * B) * w189011 y V := by ring
            _ ≤ (ε₃ / 2) * w189011 y V := mul_le_mul_of_nonneg_right w841213 hf
            _ ≤ ε₁ * w189011 y V := mul_le_mul_of_nonneg_right (by linarith) hf
        linarith [mul_le_mul_of_nonneg_left hd w740422.le]
    rcases le_or_gt (1 - ε) lam with hB' | hB'
    · have w846707 : 0 ≤ t y := w317784 hw (by linarith)
      have hg := abs_le.mp (w456495 y hy0).1
      have w275887 : y ∈ K := ⟨hy, by
        simp only [mem_preimage, mem_Iic]
        linarith [htv y]⟩
      refine w652582 y w275887 hy.1 χ ?_ ?_
      · have := w489175 hw (s := t y) (by linarith)
        rw [w545813]
        linarith [htv y]
      · intro V _
        rw [w052155 y hy0 V]
        have hf := w687821 y hy.1 V
        have hd := (abs_le.mp (hlt y hy.1 V)).2
        have hq : 0 ≤ lam * (1 - lam) / w * ‖v809484 (fun z => (t z : ℂ)) y V‖ ^ 2 := by positivity
        have w656234 : w292380 ψ₁ y V = w292380 ψ y V + w292380 g y V := w931118 (w763329 hψ hy0) (w763329 w549444 hy0) V
        have hgl := (abs_le.mp ((w456495 y hy0).2 V)).2
        have h1 : (1 - lam) * (B * w189011 y V) ≤ (ε₂ / 2) * w189011 y V := by
          calc (1 - lam) * (B * w189011 y V) ≤ ε * (B * w189011 y V) :=
                mul_le_mul_of_nonneg_right (by linarith) (by positivity)
            _ = (ε * B) * w189011 y V := by ring
            _ ≤ (ε₃ / 2) * w189011 y V := mul_le_mul_of_nonneg_right w841213 hf
            _ ≤ (ε₂ / 2) * w189011 y V := mul_le_mul_of_nonneg_right (by linarith) hf
        have h3 : η₁ * w189011 y V ≤ (ε₂ / 2) * w189011 y V := mul_le_mul_of_nonneg_right w500464 hf
        linarith [mul_le_mul_of_nonneg_left hd (by linarith : (0 : ℝ) ≤ 1 - lam)]
    have habs : |t y| < w * L := w766016 hw hε hA hB'
    have w595624 : m ≤ P y := w022361 y hy (by linarith)
    have w342177 : ε / (2 * w) ≤ lam * (1 - lam) / w := by
      rw [div_le_div_iff₀ (by positivity) hw]
      have : ε / 2 ≤ lam * (1 - lam) := by nlinarith
      linarith [mul_le_mul_of_nonneg_right this hw.le]
    have w038678 : ∀ i, C.v489398 δ χ y (w479701 i y) ≤
        B * w189011 y (w479701 i y) - lam * (1 - lam) / w * ‖v809484 (fun z => (t z : ℂ)) y (w479701 i y)‖ ^ 2 := by
      intro i
      rw [w365541 y hy0]
      have hf := w687821 y hy.1 (w479701 i y)
      have h1 := (abs_le.mp ((hb₁ y hy.1).2 (w479701 i y)).1).2
      have h2 := (abs_le.mp ((hb₂ y hy.1).2 (w479701 i y)).1).2
      have w860464 : b₁ * w189011 y (w479701 i y) ≤ |b₁| * w189011 y (w479701 i y) :=
        mul_le_mul_of_nonneg_right (le_abs_self _) hf
      have h2' : b₂ * w189011 y (w479701 i y) ≤ |b₂| * w189011 y (w479701 i y) :=
        mul_le_mul_of_nonneg_right (le_abs_self _) hf
      have hb1 : 0 ≤ |b₁| * w189011 y (w479701 i y) := by positivity
      have hb2 : 0 ≤ |b₂| * w189011 y (w479701 i y) := by positivity
      linarith [mul_le_mul_of_nonneg_left (h1.trans w860464) (by linarith : (0 : ℝ) ≤ 1 - lam),
        mul_le_mul_of_nonneg_left (h2.trans h2') w740422.le, mul_nonneg w740422.le hb1,
        mul_le_mul_of_nonneg_right w585435.le hb2]
    have hsum : ∑ i, C.v489398 δ χ y (w479701 i y) < ∑ _i : Fin R, (0 : ℝ) := by
      rw [Finset.sum_const_zero]
      calc ∑ i, C.v489398 δ χ y (w479701 i y)
          ≤ ∑ i, (B * w189011 y (w479701 i y) -
              lam * (1 - lam) / w * ‖v809484 (fun z => (t z : ℂ)) y (w479701 i y)‖ ^ 2) :=
            Finset.sum_le_sum fun i _ => w038678 i
        _ = B * ∑ i, w189011 y (w479701 i y) - lam * (1 - lam) / w * P y := by
            rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        _ ≤ B * F' - ε / (2 * w) * m := by
            have w203289 : ∑ i, w189011 y (w479701 i y) ≤ F' := (hF y hy).trans (le_max_left _ _)
            have := mul_le_mul w342177 w595624 hm.le hk
            linarith [mul_le_mul_of_nonneg_left w203289 hB]
        _ < 0 := by linarith
    obtain ⟨i, -, hi⟩ := Finset.exists_lt_of_sum_lt hsum
    exact ((w266020 N n C δ hn).2.2.1 χ w011001 y hy.1).2.2 (w479701 i y) (w395449 y hy.1 i) hi
  have w636139 : C.w570344 δ χ := by
    refine ⟨w011001, fun y hy => ?_⟩
    obtain ⟨c, hc, y', hy', rfl⟩ := w279475 C.toCone (fun z hz c hc => ((w606704.2.2 z hz).1 c hc).1) hy
    exact ((w266020 N n C δ hn).2.2.1 χ w011001 y' hy'.1).1 c hc (w214877 y' hy')
  refine ⟨χ, w636139, fun y hy => ⟨?_, ?_⟩⟩
  · rw [w545813]
    linarith [w204315 hw.le (t y)]
  · rw [w545813]
    have h1 := w679393 hw (t y)
    have hg := abs_le.mp (w456495 y (w183632 y hy)).1
    linarith [htv y]

end w439130.w772194.v795747
