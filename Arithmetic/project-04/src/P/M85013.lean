import P.M61363

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff ComplexConjugate

namespace w439130.w772194.w832708

variable {n : ℕ}

private lemma w558499 {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
    {Ω : Set (v506607 n)} (w976298 : IsOpen Ω) {u θ : v506607 n → 𝔸} (hu : ContDiffOn ℝ ∞ u Ω)
    (hθ : ContDiff ℝ ∞ θ) (hs : tsupport θ ⊆ Ω) : ContDiff ℝ ∞ fun y => u y * θ y := by
  rw [contDiff_iff_contDiffAt]
  intro y
  by_cases hy : y ∈ Ω
  · exact (hu.contDiffAt (w976298.mem_nhds hy)).mul hθ.contDiffAt
  · have h0 : θ =ᶠ[𝓝 y] 0 := notMem_tsupport_iff_eventuallyEq.1 (fun h => hy (hs h))
    have : (fun y => u y * θ y) =ᶠ[𝓝 y] fun _ => 0 := by
      filter_upwards [h0] with z hz
      simp [hz]
    exact contDiffAt_const.congr_of_eventuallyEq this

private lemma w310372 {f g : v506607 n → ℝ} {y : v506607 n} (h : f =ᶠ[𝓝 y] g) (v : v506607 n) :
    w292380 f y v = w292380 g y v := by
  unfold w292380
  rw [h.fderiv.fderiv_eq]

private lemma w865567 {f g : v506607 n → ℂ} {y : v506607 n} (h : f =ᶠ[𝓝 y] g) (v : v506607 n) :
    v809484 f y v = v809484 g y v := by
  unfold v809484
  rw [h.fderiv_eq]

private lemma w542995 {f g : v506607 n → ℂ} {y : v506607 n} (h : f =ᶠ[𝓝 y] g) (v : v506607 n) :
    w117638 f y v = w117638 g y v := by
  unfold w117638
  rw [h.fderiv_eq]

private def w302613 (u : v506607 n → ℝ) (y v : v506607 n) : ℂ :=
  ((fderiv ℝ u y v : ℂ) - I * (fderiv ℝ u y (I • v) : ℂ)) / 2

private lemma w605551 {u : v506607 n → ℝ} {y : v506607 n} (hu : DifferentiableAt ℝ u y) (v : v506607 n) :
    v809484 (fun z => (u z : ℂ)) y v = w302613 u y v := by
  have : fderiv ℝ (fun z => (u z : ℂ)) y = ofRealCLM.comp (fderiv ℝ u y) :=
    (ofRealCLM.hasFDerivAt.comp y hu.hasFDerivAt).fderiv
  simp [v809484, w302613, this]

private lemma w033457 {f g : v506607 n → ℂ} {y : v506607 n} (hf : DifferentiableAt ℝ f y)
    (hg : DifferentiableAt ℝ g y) (v : v506607 n) :
    v809484 (fun z => f z * g z) y v = v809484 f y v * g y + f y * v809484 g y v := by
  have : fderiv ℝ (fun z => f z * g z) y = f y • fderiv ℝ g y + g y • fderiv ℝ f y := fderiv_mul hf hg
  simp only [v809484, this, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
  ring

private lemma w886094 {u : v506607 n → ℝ} {y : v506607 n} (hu : DifferentiableAt ℝ u y) (v : v506607 n) :
    v809484 (fun z => (Real.exp (u z) : ℂ)) y v = Real.exp (u y) * w302613 u y v := by
  rw [w605551 (hu.exp) v]
  have : fderiv ℝ (fun z => Real.exp (u z)) y = Real.exp (u y) • fderiv ℝ u y := by
    simpa using (hu.hasFDerivAt.exp).fderiv
  simp only [w302613, this, ContinuousLinearMap.smul_apply, smul_eq_mul, ofReal_mul]
  ring

private lemma w109052 {u w : v506607 n → ℝ} {y : v506607 n} (hu : DifferentiableAt ℝ u y)
    (hw : DifferentiableAt ℝ w y) (v : v506607 n) : w302613 (fun z => u z - w z) y v = w302613 u y v - w302613 w y v := by
  have : fderiv ℝ (fun z => u z - w z) y = fderiv ℝ u y - fderiv ℝ w y := fderiv_sub hu hw
  simp only [w302613, this, ContinuousLinearMap.sub_apply, ofReal_sub]
  ring

private lemma w227336 {f : v506607 n → ℂ} (hf : AEStronglyMeasurable f volume)
    (h : ∫⁻ y, ENNReal.ofReal (‖f y‖ ^ 2) < ⊤) : MemLp f 2 := by
  rw [memLp_two_iff_integrable_sq_norm hf]
  refine ⟨hf.norm.pow 2, ?_⟩
  have e : ∀ y, ‖‖f y‖ ^ 2‖ₑ = ENNReal.ofReal (‖f y‖ ^ 2) := fun y => Real.enorm_eq_ofReal (by positivity)
  simp only [HasFiniteIntegral, e]
  exact h

private lemma w984601 {f : v506607 n → ℝ} (hf : AEStronglyMeasurable f volume)
    (h0 : ∀ y, 0 ≤ f y) (h : ∫⁻ y, ENNReal.ofReal (f y) < ⊤) : Integrable f := by
  refine ⟨hf, ?_⟩
  have e : ∀ y, ‖f y‖ₑ = ENNReal.ofReal (f y) := fun y => Real.enorm_eq_ofReal (h0 y)
  simp only [HasFiniteIntegral, e]
  exact h

private lemma w837117 {f g : v506607 n → ℂ} (hf : MemLp f 2) (hg : Continuous g)
    (hgs : HasCompactSupport g) : Integrable fun y => f y * g y :=
  hf.integrable_mul (q := 2) (hg.memLp_of_hasCompactSupport hgs)

private lemma w612437 (v : v506607 n) : ‖v‖ ^ 2 ≤ w142498 v := by
  have h0 : 0 ≤ w142498 v := Finset.sum_nonneg fun i _ => by positivity
  have : ‖v‖ ≤ Real.sqrt (w142498 v) := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun j => ?_
    refine Real.le_sqrt_of_sq_le ?_
    exact Finset.single_le_sum (f := fun i => ‖v i‖ ^ 2) (fun i _ => by positivity) (Finset.mem_univ j)
  calc ‖v‖ ^ 2 ≤ Real.sqrt (w142498 v) ^ 2 := by gcongr
    _ = w142498 v := Real.sq_sqrt h0

private lemma w697536 (f : v506607 n → ℝ) (y v : v506607 n) :
    |w292380 f y v| ≤ ‖fderiv ℝ (fderiv ℝ f) y‖ * w142498 v / 2 := by
  have h1 : ‖fderiv ℝ (fderiv ℝ f) y v v‖ ≤ ‖fderiv ℝ (fderiv ℝ f) y‖ * ‖v‖ * ‖v‖ :=
    (fderiv ℝ (fderiv ℝ f) y).le_opNorm₂ v v
  have h2 : ‖fderiv ℝ (fderiv ℝ f) y (I • v) (I • v)‖ ≤ ‖fderiv ℝ (fderiv ℝ f) y‖ * ‖v‖ * ‖v‖ := by
    have := (fderiv ℝ (fderiv ℝ f) y).le_opNorm₂ (I • v) (I • v)
    simpa [norm_smul] using this
  have h3 := w612437 v
  have h4 : 0 ≤ ‖fderiv ℝ (fderiv ℝ f) y‖ := norm_nonneg _
  unfold w292380
  rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < 4)]
  have := abs_add_le (fderiv ℝ (fderiv ℝ f) y v v) (fderiv ℝ (fderiv ℝ f) y (I • v) (I • v))
  rw [Real.norm_eq_abs] at h1 h2
  nlinarith [mul_le_mul_of_nonneg_left h3 h4]

private lemma w620516 (f : v506607 n → ℝ) (y : v506607 n) : w292380 f y 0 = 0 := by
  simp [w292380]

private lemma w420384 {u : v506607 n → ℝ} (hu : ContDiff ℝ ∞ u) (v : v506607 n) :
    Continuous fun y => w302613 u y v := by
  have h := hu.continuous_fderiv (by simp)
  have h1 : Continuous fun y => fderiv ℝ u y v := h.clm_apply continuous_const
  have h2 : Continuous fun y => fderiv ℝ u y (I • v) := h.clm_apply continuous_const
  exact ((continuous_ofReal.comp h1).sub (continuous_const.mul (continuous_ofReal.comp h2))).div_const 2

private lemma w363884 {θ : v506607 n → ℂ} (hθ : ContDiff ℝ ∞ θ) (v : v506607 n) :
    Continuous fun y => v809484 θ y v := by
  have h := hθ.continuous_fderiv (by simp)
  have h1 : Continuous fun y => fderiv ℝ θ y v := h.clm_apply continuous_const
  have h2 : Continuous fun y => fderiv ℝ θ y (I • v) := h.clm_apply continuous_const
  exact (h1.sub (continuous_const.mul h2)).div_const 2

private lemma w435295 {θ : v506607 n → ℂ} (hθ : HasCompactSupport θ) (v : v506607 n) :
    HasCompactSupport fun y => v809484 θ y v := by
  have h := hθ.fderiv (𝕜 := ℝ)
  exact h.comp_left (g := fun L : v506607 n →L[ℝ] ℂ => (L v - I * L (I • v)) / 2) (by simp)

private lemma w505993 {u : v506607 n → ℝ} (hu : ContDiff ℝ ∞ u) :
    Continuous fun p : v506607 n × v506607 n => w292380 u p.1 p.2 := by
  have h1 : ContDiff ℝ 1 (fderiv ℝ u) := hu.fderiv_right (by exact WithTop.coe_le_coe.2 le_top)
  have h2 : Continuous (fderiv ℝ (fderiv ℝ u)) := h1.continuous_fderiv (by simp)
  unfold w292380
  have a : Continuous fun p : v506607 n × v506607 n => fderiv ℝ (fderiv ℝ u) p.1 p.2 p.2 :=
    ((h2.comp continuous_fst).clm_apply continuous_snd).clm_apply continuous_snd
  have b : Continuous fun p : v506607 n × v506607 n => fderiv ℝ (fderiv ℝ u) p.1 (I • p.2) (I • p.2) :=
    ((h2.comp continuous_fst).clm_apply (continuous_snd.const_smul I)).clm_apply
      (continuous_snd.const_smul I)
  exact (a.add b).div_const 4

private lemma w086785 : Continuous (w142498 : v506607 n → ℝ) := by
  unfold w142498
  fun_prop

private lemma w218401 (a b : v506607 n) : ‖∑ j, a j * b j‖ ^ 2 ≤ w142498 a * w142498 b := by
  have h1 : ‖∑ j, a j * b j‖ ≤ ∑ j, ‖a j‖ * ‖b j‖ :=
    (norm_sum_le _ _).trans (le_of_eq (by simp))
  calc ‖∑ j, a j * b j‖ ^ 2 ≤ (∑ j, ‖a j‖ * ‖b j‖) ^ 2 := by gcongr
    _ ≤ (∑ j, ‖a j‖ ^ 2) * ∑ j, ‖b j‖ ^ 2 := Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    _ = w142498 a * w142498 b := rfl

theorem w519053 (hW : w095509) {Ω : Set (v506607 n)} (w976298 : IsOpen Ω)
    {φ₀ φ ψ : v506607 n → ℝ} (w835066 : ContDiffOn ℝ ∞ φ₀ Ω) (hφ₀ : ∀ y ∈ Ω, ∀ v, 0 ≤ w292380 φ₀ y v)
    (hφ : ContDiffOn ℝ ∞ φ Ω) (hψ : ContDiffOn ℝ ∞ ψ Ω)
    (w052155 : ∀ y ∈ Ω, ∀ v, w292380 φ₀ y v + 2 * w142498 (fun j => v809484 (fun z => (ψ z : ℂ)) y (w984732 j)) * w142498 v ≤
      w292380 φ y v)
    {C : Set (v506607 n)} (hC : IsCompact C) (w166039 : C ⊆ Ω)
    {χ : v506607 n → ℝ} (hχ : w553128 Ω fun z => (χ z : ℂ)) (w366450 : ∀ᶠ z in 𝓝ˢ C, χ z = 1)
    (α : v506607 n → v506607 n) (t : v506607 n → ℂ) (γ : Fin n → Fin n → v506607 n → ℂ)
    (hα : AEStronglyMeasurable α volume) (ht : AEStronglyMeasurable t volume)
    (hγ : ∀ j k, AEStronglyMeasurable (γ j k) volume)
    (w513125 : ∀ y ∉ C, α y = 0) (w763924 : ∀ y ∉ C, t y = 0) (w097362 : ∀ y ∉ C, ∀ j k, γ j k y = 0)
    (w150875 : ∫⁻ y, ENNReal.ofReal (w142498 (α y)) < ⊤) (w262778 : ∫⁻ y, ENNReal.ofReal (‖t y‖ ^ 2) < ⊤)
    (w075378 : ∀ j k, ∫⁻ y, ENNReal.ofReal (‖γ j k y‖ ^ 2) < ⊤)
    (hT : ∀ θ, w553128 Ω θ → ∫ y, (∑ j, α y j * v809484 θ y (w984732 j)) * (Real.exp (-(φ y - ψ y)) : ℂ) =
      ∫ y, t y * θ y * (Real.exp (-(φ y - 2 * ψ y)) : ℂ))
    (hS : ∀ θ, w553128 Ω θ → ∀ j k, ∫ y, γ j k y * θ y =
      -∫ y, (α y k * w117638 θ y (w984732 j) - α y j * w117638 θ y (w984732 k))) :
    ∫⁻ y, ENNReal.ofReal (w292380 φ₀ y (α y) * Real.exp (-φ y)) ≤
      2 * (∫⁻ y, ENNReal.ofReal (‖t y‖ ^ 2 * Real.exp (-(φ y - 2 * ψ y)))) +
        (∑ j, ∑ k, ∫⁻ y, ENNReal.ofReal (‖γ j k y‖ ^ 2 * Real.exp (-φ y))) / 2 := by
  classical
  obtain ⟨hχs, w298630, w358694⟩ := hχ
  have hsupp : Function.support (fun z => (χ z : ℂ)) = Function.support χ := by
    ext z; simp
  have w712017 : ContDiff ℝ ∞ χ := by
    have := (Complex.reCLM.contDiff (n := ∞)).comp hχs
    simpa [Function.comp_def] using this
  have w226780 : tsupport χ ⊆ Ω := by
    simpa [tsupport, hsupp] using w358694
  set w190294 : v506607 n → ℝ := fun y => φ y * χ y with hφt
  set w759385 : v506607 n → ℝ := fun y => ψ y * χ y with w032352
  have w285991 : ContDiff ℝ ∞ w190294 := w558499 w976298 hφ w712017 w226780
  have w866380 : ContDiff ℝ ∞ w759385 := w558499 w976298 hψ w712017 w226780
  have w759043 : ∀ y, DifferentiableAt ℝ w190294 y := fun y => (w285991.differentiable (by simp)).differentiableAt
  have hdψ : ∀ y, DifferentiableAt ℝ w759385 y := fun y => (w866380.differentiable (by simp)).differentiableAt
  have hloc : ∀ y ∈ C, ∀ᶠ z in 𝓝 y, χ z = 1 := fun y hy => w366450.filter_mono (nhds_le_nhdsSet hy)
  have w063781 : ∀ y ∈ C, w190294 =ᶠ[𝓝 y] φ := fun y hy => by
    filter_upwards [hloc y hy] with z hz
    simp [hφt, hz]
  have w313463 : ∀ y ∈ C, w759385 =ᶠ[𝓝 y] ψ := fun y hy => by
    filter_upwards [hloc y hy] with z hz
    simp [w032352, hz]
  have w103759 : ∀ y ∈ C, w190294 y = φ y := fun y hy => (w063781 y hy).eq_of_nhds
  have w536362 : ∀ y ∈ C, w759385 y = ψ y := fun y hy => (w313463 y hy).eq_of_nhds
  set d : Fin n → v506607 n → ℂ := fun j y => w302613 w190294 y (w984732 j) - w302613 w759385 y (w984732 j) with hd
  have hdc : ∀ j, Continuous (d j) := fun j =>
    (w420384 w285991 (w984732 j)).sub (w420384 w866380 (w984732 j))
  set β : v506607 n → ℂ := fun y => ∑ j, α y j * d j y - t y * (Real.exp (w759385 y) : ℂ) with hβ
  have w375114 : ∀ f : v506607 n → ℝ, Continuous f → ∃ M, ∀ y ∈ C, |f y| ≤ M := fun f hf => by
    obtain ⟨M, hM⟩ := hC.exists_bound_of_continuousOn hf.continuousOn
    exact ⟨M, fun y hy => by simpa [Real.norm_eq_abs] using hM y hy⟩
  have w098946 : ∀ j, AEStronglyMeasurable (fun y => α y j) volume := fun j =>
    (continuous_apply j).comp_aestronglyMeasurable hα
  have w240005 : ∀ (v : v506607 n) j, ‖v j‖ ^ 2 ≤ w142498 v := fun v j =>
    Finset.single_le_sum (f := fun i => ‖v i‖ ^ 2) (fun i _ => by positivity) (Finset.mem_univ j)
  have w724563 : ∀ v : v506607 n, 0 ≤ w142498 v := fun v => Finset.sum_nonneg fun i _ => by positivity
  have w152759 : ∀ j, MemLp (fun y => α y j) 2 := fun j =>
    w227336 (w098946 j) (lt_of_le_of_lt
      (lintegral_mono fun y => ENNReal.ofReal_le_ofReal (w240005 (α y) j)) w150875)
  have hmt : MemLp t 2 := w227336 ht w262778
  have w775995 : ∀ j k, MemLp (γ j k) 2 := fun j k => w227336 (hγ j k) (w075378 j k)
  have w984921 : Integrable fun y => w142498 (α y) :=
    w984601 (w086785.comp_aestronglyMeasurable hα) (fun y => w724563 _) w150875
  have w982066 : Integrable fun y => ‖t y‖ ^ 2 :=
    w984601 (ht.norm.pow 2) (fun y => by positivity) w262778
  have w506400 : ∀ j k, Integrable fun y => ‖γ j k y‖ ^ 2 := fun j k =>
    w984601 ((hγ j k).norm.pow 2) (fun y => by positivity) (w075378 j k)
  obtain ⟨w558391, w588167⟩ := w375114 (fun y => ∑ j, ‖d j y‖) (continuous_finsetSum _ fun j _ => (hdc j).norm)
  obtain ⟨w706401, w262441⟩ := w375114 (fun y => Real.exp (w759385 y)) (Real.continuous_exp.comp w866380.continuous)
  set M' : ℝ := max (max w558391 w706401) 0 with hM'
  have w480332 : ∀ y, ‖β y‖ ≤ M' * (∑ j, ‖α y j‖ + ‖t y‖) := by
    intro y
    by_cases hy : y ∈ C
    · have h1 : ‖β y‖ ≤ ∑ j, ‖α y j‖ * ‖d j y‖ + ‖t y‖ * Real.exp (w759385 y) := by
        refine (norm_sub_le _ _).trans (add_le_add ((norm_sum_le _ _).trans (le_of_eq (by simp))) ?_)
        simp [abs_of_pos (Real.exp_pos _)]
      have hd' : ∀ j, ‖d j y‖ ≤ M' := fun j => by
        have := w588167 y hy
        have h2 : ‖d j y‖ ≤ ∑ i, ‖d i y‖ :=
          Finset.single_le_sum (f := fun i => ‖d i y‖) (fun i _ => norm_nonneg _) (Finset.mem_univ j)
        have h3 : ∑ i, ‖d i y‖ ≤ |∑ i, ‖d i y‖| := le_abs_self _
        have : w558391 ≤ M' := le_trans (le_max_left _ _) (le_max_left _ _)
        linarith
      have w681963 : Real.exp (w759385 y) ≤ M' := by
        have := w262441 y hy
        rw [abs_of_pos (Real.exp_pos _)] at this
        exact this.trans (le_trans (le_max_right _ _) (le_max_left _ _))
      calc ‖β y‖ ≤ ∑ j, ‖α y j‖ * ‖d j y‖ + ‖t y‖ * Real.exp (w759385 y) := h1
        _ ≤ ∑ j, ‖α y j‖ * M' + ‖t y‖ * M' := by
          gcongr with j
          exact hd' j
        _ = M' * (∑ j, ‖α y j‖ + ‖t y‖) := by rw [← Finset.sum_mul]; ring
    · have : β y = 0 := by simp [hβ, w513125 y hy, w763924 y hy]
      rw [this, norm_zero]
      have : 0 ≤ M' := le_max_right _ _
      positivity
  have w116073 : AEStronglyMeasurable β volume := by
    refine (Finset.aestronglyMeasurable_fun_sum (f := fun j y => α y j * d j y) _ fun j _ => ?_).sub ?_
    · exact (w098946 j).mul (hdc j).aestronglyMeasurable
    · exact ht.mul (continuous_ofReal.comp (Real.continuous_exp.comp w866380.continuous)).aestronglyMeasurable
  have w265939 : MemLp β 2 := by
    have hg : MemLp (fun y => M' * (∑ j, ‖α y j‖ + ‖t y‖)) 2 :=
      ((memLp_finsetSum _ fun j _ => (w152759 j).norm).add hmt.norm).const_mul M'
    refine hg.of_le w116073 (Eventually.of_forall fun y => (w480332 y).trans (le_of_eq ?_))
    rw [Real.norm_eq_abs, abs_of_nonneg]
    have : 0 ≤ M' := le_max_right _ _
    positivity
  obtain ⟨R, hR⟩ := hC.isBounded.subset_closedBall 0
  have hout : ∀ y, R < ‖y‖ → y ∉ C := fun y hy w567796 => by
    have := hR w567796
    rw [mem_closedBall_zero_iff] at this
    linarith
  have hE : ContDiff ℝ ∞ fun y => (Real.exp (w190294 y - w759385 y) : ℂ) := by
    have := ofRealCLM.contDiff.comp ((w285991.sub w866380).exp)
    simpa [Function.comp_def] using this
  have w521457 : ∀ θ, w553128 univ θ → ∫ y, β y * θ y = -∫ y, ∑ j, α y j * v809484 θ y (w984732 j) := by
    intro θ hθ
    obtain ⟨hθs, w103763, -⟩ := hθ
    set ϑ : v506607 n → ℂ := fun y => (χ y : ℂ) * (θ y * (Real.exp (w190294 y - w759385 y) : ℂ)) with w370961
    have w468955 : w553128 Ω ϑ :=
      ⟨hχs.mul (hθs.mul hE), w298630.mul_right, (tsupport_mul_subset_left).trans w358694⟩
    have w047994 : ∀ y, (∑ j, α y j * v809484 ϑ y (w984732 j)) * (Real.exp (-(φ y - ψ y)) : ℂ) =
        ∑ j, α y j * v809484 θ y (w984732 j) + θ y * ∑ j, α y j * d j y := by
      intro y
      by_cases hy : y ∈ C
      · have w000881 : ϑ =ᶠ[𝓝 y] fun z => θ z * (Real.exp (w190294 z - w759385 z) : ℂ) := by
          filter_upwards [hloc y hy] with z hz
          simp [w370961, hz]
        have w794449 : DifferentiableAt ℝ θ y := (hθs.differentiable (by simp)).differentiableAt
        have w426862 : DifferentiableAt ℝ (fun z => (Real.exp (w190294 z - w759385 z) : ℂ)) y :=
          (hE.differentiable (by simp)).differentiableAt
        have w450383 : ∀ j, v809484 ϑ y (w984732 j) = v809484 θ y (w984732 j) * (Real.exp (w190294 y - w759385 y) : ℂ) +
            θ y * ((Real.exp (w190294 y - w759385 y) : ℂ) * d j y) := by
          intro j
          rw [w865567 w000881, w033457 w794449 w426862,
            w886094 (u := fun z => w190294 z - w759385 z) ((w759043 y).sub (hdψ y)), w109052 (w759043 y) (hdψ y)]
        have w748464 : (Real.exp (w190294 y - w759385 y) : ℂ) * (Real.exp (-(φ y - ψ y)) : ℂ) = 1 := by
          rw [← ofReal_mul, ← Real.exp_add, w103759 y hy, w536362 y hy]
          simp
        simp only [w450383, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        linear_combination (α y j * v809484 θ y (w984732 j) + θ y * (α y j * d j y)) * w748464
      · simp [w513125 y hy]
    have w260135 : ∀ y, t y * ϑ y * (Real.exp (-(φ y - 2 * ψ y)) : ℂ) = t y * θ y * (Real.exp (w759385 y) : ℂ) := by
      intro y
      by_cases hy : y ∈ C
      · have h1 : χ y = 1 := (hloc y hy).self_of_nhds
        have h2 : (Real.exp (w190294 y - w759385 y) : ℂ) * (Real.exp (-(φ y - 2 * ψ y)) : ℂ) =
            (Real.exp (w759385 y) : ℂ) := by
          rw [← ofReal_mul, ← Real.exp_add, w103759 y hy, w536362 y hy]
          congr 2
          ring
        simp only [w370961, h1, ofReal_one, one_mul]
        linear_combination (t y * θ y) * h2
      · simp [w763924 y hy]
    have key : ∫ y, (∑ j, α y j * v809484 θ y (w984732 j) + θ y * ∑ j, α y j * d j y) =
        ∫ y, t y * θ y * (Real.exp (w759385 y) : ℂ) := by
      have := hT ϑ w468955
      rwa [integral_congr_ae (Eventually.of_forall w047994), integral_congr_ae (Eventually.of_forall w260135)] at this
    have w774279 : Integrable fun y => ∑ j, α y j * v809484 θ y (w984732 j) :=
      integrable_finsetSum _ fun j _ =>
        w837117 (w152759 j) (w363884 hθs _) (w435295 w103763 _)
    have w932084 : Integrable fun y => θ y * ∑ j, α y j * d j y := by
      have : (fun y => θ y * ∑ j, α y j * d j y) = fun y => ∑ j, α y j * (θ y * d j y) := by
        funext y
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [this]
      exact integrable_finsetSum _ fun j _ =>
        w837117 (w152759 j) (hθs.continuous.mul (hdc j)) w103763.mul_right
    have w662666 : Integrable fun y => t y * θ y * (Real.exp (w759385 y) : ℂ) := by
      have : (fun y => t y * θ y * (Real.exp (w759385 y) : ℂ)) =
          fun y => t y * (θ y * (Real.exp (w759385 y) : ℂ)) := by
        funext y; ring
      rw [this]
      exact w837117 hmt
        (hθs.continuous.mul (continuous_ofReal.comp (Real.continuous_exp.comp w866380.continuous)))
        w103763.mul_right
    have w400197 : (fun y => β y * θ y) =
        fun y => θ y * ∑ j, α y j * d j y - t y * θ y * (Real.exp (w759385 y) : ℂ) := by
      funext y
      simp only [hβ]
      ring
    rw [w400197, integral_sub w932084 w662666, ← key, integral_add w774279 w932084]
    ring
  have w762584 : ∀ θ, w553128 univ θ → ∀ j k, ∫ y, γ j k y * θ y =
      -∫ y, (α y k * w117638 θ y (w984732 j) - α y j * w117638 θ y (w984732 k)) := by
    intro θ hθ j k
    obtain ⟨hθs, w103763, -⟩ := hθ
    set ϑ : v506607 n → ℂ := fun y => (χ y : ℂ) * θ y with w370961
    have w468955 : w553128 Ω ϑ := ⟨hχs.mul hθs, w298630.mul_right, (tsupport_mul_subset_left).trans w358694⟩
    have w413276 : ∀ y, γ j k y * ϑ y = γ j k y * θ y := by
      intro y
      by_cases hy : y ∈ C
      · simp [w370961, (hloc y hy).self_of_nhds]
      · simp [w097362 y hy]
    have w565278 : ∀ y, α y k * w117638 ϑ y (w984732 j) - α y j * w117638 ϑ y (w984732 k) =
        α y k * w117638 θ y (w984732 j) - α y j * w117638 θ y (w984732 k) := by
      intro y
      by_cases hy : y ∈ C
      · have w000881 : ϑ =ᶠ[𝓝 y] θ := by
          filter_upwards [hloc y hy] with z hz
          simp [w370961, hz]
        rw [w542995 w000881, w542995 w000881]
      · simp [w513125 y hy]
    have := hS ϑ w468955 j k
    rwa [integral_congr_ae (Eventually.of_forall w413276), integral_congr_ae (Eventually.of_forall w565278)] at this
  have w445303 := hW n w190294 (fun j y => α y j) β γ R w285991 w152759 w265939 w775995
    (fun y hy => ⟨by simp [hβ, w513125 y (hout y hy), w763924 y (hout y hy)],
      fun j => ⟨by simp [w513125 y (hout y hy)], fun k => w097362 y (hout y hy) j k⟩⟩)
    (fun θ hθ => ⟨w521457 θ hθ, w762584 θ hθ⟩)
  set e : v506607 n → ℝ := fun y => Real.exp (-w190294 y) with he
  have w682459 : Continuous e := Real.continuous_exp.comp w285991.continuous.neg
  set w417289 : v506607 n → ℝ := fun y => 2 * w142498 (fun j => w302613 w759385 y (w984732 j)) * e y with hFa
  have w872374 : Continuous w417289 :=
    (continuous_const.mul (w086785.comp (continuous_pi fun j => w420384 w866380 (w984732 j)))).mul w682459
  set w863139 : v506607 n → ℝ := fun y => Real.exp (-(w190294 y - 2 * w759385 y)) with w261015
  have w813143 : Continuous w863139 :=
    Real.continuous_exp.comp ((w285991.continuous.sub (continuous_const.mul w866380.continuous)).neg)
  set S : v506607 n → ℝ := fun y => (∑ j, ∑ k, ‖γ j k y‖ ^ 2) / 2 with hS'
  have hS0 : ∀ y, 0 ≤ S y := fun y => by positivity
  have hIS : Integrable S :=
    (integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun k _ => w506400 j k).div_const 2
  have w282864 : ∀ (F g : v506607 n → ℝ), Continuous F → Integrable g → (∀ y, 0 ≤ g y) →
      (∀ y ∉ C, g y = 0) → Integrable fun y => F y * g y := by
    intro F g hF hg hg0 w822889
    obtain ⟨M, hM⟩ := w375114 F hF
    refine Integrable.mono' (hg.const_mul M) (hF.aestronglyMeasurable.mul hg.aestronglyMeasurable)
      (Eventually.of_forall fun y => ?_)
    by_cases hy : y ∈ C
    · rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hg0 y)]
      exact mul_le_mul_of_nonneg_right (hM y hy) (hg0 y)
    · simp [w822889 y hy]
  have w996240 : ∀ y ∉ C, w142498 (α y) = 0 := fun y hy => by simp [w513125 y hy, w142498]
  have w939974 : Integrable fun y => w417289 y * w142498 (α y) :=
    w282864 w417289 _ w872374 w984921 (fun y => w724563 _) w996240
  have w546699 : Integrable fun y => w863139 y * ‖t y‖ ^ 2 :=
    w282864 w863139 _ w813143 w982066 (fun y => by positivity) (fun y hy => by simp [w763924 y hy])
  have w958087 : Integrable fun y => e y * S y :=
    w282864 e S w682459 hIS hS0 (fun y hy => by simp [hS', w097362 y hy])
  have w750152 : Continuous (fderiv ℝ (fderiv ℝ w190294)) :=
    (w285991.fderiv_right (m := 1) (by exact WithTop.coe_le_coe.2 le_top)).continuous_fderiv
      (by simp)
  have w536918 : Integrable fun y => w292380 w190294 y (α y) * e y := by
    have hb := w282864 (fun y => ‖fderiv ℝ (fderiv ℝ w190294) y‖ * e y / 2) _ ((w750152.norm.mul w682459).div_const 2)
      w984921 (fun y => w724563 _) w996240
    refine Integrable.mono' hb (((w505993 w285991).comp_aestronglyMeasurable
      (aestronglyMeasurable_id.prodMk hα)).mul w682459.aestronglyMeasurable) (Eventually.of_forall fun y => ?_)
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have := w697536 w190294 y (α y)
    have he0 : 0 < e y := Real.exp_pos _
    calc |w292380 w190294 y (α y)| * e y ≤ ‖fderiv ℝ (fderiv ℝ w190294) y‖ * w142498 (α y) / 2 * e y := by gcongr
      _ = ‖fderiv ℝ (fderiv ℝ w190294) y‖ * e y / 2 * w142498 (α y) := by ring
  have w413276 : ∀ y, (‖β y - ∑ j, v809484 (fun z => (w190294 z : ℂ)) y (w984732 j) * α y j‖ ^ 2 +
      (∑ j, ∑ k, ‖γ j k y‖ ^ 2) / 2) * Real.exp (-w190294 y) ≤
      w417289 y * w142498 (α y) + 2 * (w863139 y * ‖t y‖ ^ 2) + e y * S y := by
    intro y
    by_cases hy : y ∈ C
    · have w926877 : ∀ j, v809484 (fun z => (w190294 z : ℂ)) y (w984732 j) = w302613 w190294 y (w984732 j) := fun j =>
        w605551 (w759043 y) _
      set a : ℂ := ∑ j, α y j * w302613 w759385 y (w984732 j) with ha
      set b : ℂ := t y * (Real.exp (w759385 y) : ℂ) with hb
      have hx : β y - ∑ j, v809484 (fun z => (w190294 z : ℂ)) y (w984732 j) * α y j = -(a + b) := by
        have h1 : ∑ j, w302613 w190294 y (w984732 j) * α y j = ∑ j, α y j * w302613 w190294 y (w984732 j) :=
          Finset.sum_congr rfl fun j _ => mul_comm _ _
        simp only [hβ, hd, w926877, h1, ha, hb, mul_sub, Finset.sum_sub_distrib]
        ring
      have hna : ‖a‖ ^ 2 ≤ w142498 (α y) * w142498 (fun j => w302613 w759385 y (w984732 j)) :=
        w218401 (α y) (fun j => w302613 w759385 y (w984732 j))
      have hnb : ‖b‖ = ‖t y‖ * Real.exp (w759385 y) := by
        rw [hb, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      have hab : ‖-(a + b)‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
        rw [norm_neg]
        have := norm_add_le a b
        have h0 : 0 ≤ ‖a + b‖ := norm_nonneg _
        nlinarith [sq_nonneg (‖a‖ - ‖b‖), norm_nonneg a, norm_nonneg b]
      have w330480 : w863139 y = Real.exp (w759385 y) ^ 2 * e y := by
        simp only [w261015, he, sq, ← Real.exp_add]
        congr 1
        ring
      have he0 : 0 ≤ e y := (Real.exp_pos _).le
      rw [hx, w330480]
      have key : ‖-(a + b)‖ ^ 2 ≤ 2 * (w142498 (α y) * w142498 (fun j => w302613 w759385 y (w984732 j))) +
          2 * (‖t y‖ ^ 2 * Real.exp (w759385 y) ^ 2) := by
        have : ‖b‖ ^ 2 = ‖t y‖ ^ 2 * Real.exp (w759385 y) ^ 2 := by rw [hnb]; ring
        linarith
      have : (‖-(a + b)‖ ^ 2 + (∑ j, ∑ k, ‖γ j k y‖ ^ 2) / 2) * Real.exp (-w190294 y) =
          ‖-(a + b)‖ ^ 2 * e y + e y * S y := by
        simp only [he, hS']
        ring
      rw [this]
      have := mul_le_mul_of_nonneg_right key he0
      simp only [hFa]
      nlinarith
    · have w814361 : β y = 0 := by simp [hβ, w513125 y hy, w763924 y hy]
      simp [w814361, w513125 y hy, w763924 y hy, w142498, hS', he, w097362 y hy]
  have w565278 : ∀ y, w292380 φ₀ y (α y) * Real.exp (-φ y) + w417289 y * w142498 (α y) ≤ w292380 w190294 y (α y) * e y ∧
      0 ≤ w292380 φ₀ y (α y) * Real.exp (-φ y) := by
    intro y
    by_cases hy : y ∈ C
    · have hl : w292380 w190294 y (α y) = w292380 φ y (α y) := w310372 (w063781 y hy) _
      have hr : (fun j => w302613 w759385 y (w984732 j)) = fun j => v809484 (fun z => (ψ z : ℂ)) y (w984732 j) := by
        funext j
        rw [← w605551 (hdψ y)]
        exact w865567 (by filter_upwards [w313463 y hy] with z hz; simp [hz]) _
      have h1 := w052155 y (w166039 hy) (α y)
      have hE : 0 < Real.exp (-φ y) := Real.exp_pos _
      refine ⟨?_, mul_nonneg (hφ₀ y (w166039 hy) _) hE.le⟩
      simp only [hFa, he, hl, w103759 y hy, hr]
      nlinarith [mul_le_mul_of_nonneg_right h1 hE.le]
    · rw [w513125 y hy]
      simp [w620516, w142498]
  have hW' : ∫ y, w292380 w190294 y (α y) * e y ≤ ∫ y, (‖β y - ∑ j, v809484 (fun z => (w190294 z : ℂ)) y (w984732 j) * α y j‖ ^ 2 +
      (∑ j, ∑ k, ‖γ j k y‖ ^ 2) / 2) * Real.exp (-w190294 y) := w445303
  have IR : Integrable fun y => w417289 y * w142498 (α y) + 2 * (w863139 y * ‖t y‖ ^ 2) + e y * S y :=
    (w939974.add (w546699.const_mul 2)).add w958087
  have h2 : ∫ y, (‖β y - ∑ j, v809484 (fun z => (w190294 z : ℂ)) y (w984732 j) * α y j‖ ^ 2 +
      (∑ j, ∑ k, ‖γ j k y‖ ^ 2) / 2) * Real.exp (-w190294 y) ≤
      ∫ y, (w417289 y * w142498 (α y) + 2 * (w863139 y * ‖t y‖ ^ 2) + e y * S y) :=
    integral_mono_of_nonneg (Eventually.of_forall fun y => by positivity) IR (Eventually.of_forall w413276)
  have h3 : ∫ y, (w292380 w190294 y (α y) * e y - w417289 y * w142498 (α y)) ≤
      2 * (∫ y, w863139 y * ‖t y‖ ^ 2) + ∫ y, e y * S y := by
    rw [integral_sub w536918 w939974]
    have w528799 : Integrable fun y => w417289 y * w142498 (α y) + 2 * (w863139 y * ‖t y‖ ^ 2) := w939974.add (w546699.const_mul 2)
    have w813573 : Integrable fun y => 2 * (w863139 y * ‖t y‖ ^ 2) := w546699.const_mul 2
    have w180622 : ∫ y, (w417289 y * w142498 (α y) + 2 * (w863139 y * ‖t y‖ ^ 2) + e y * S y) =
        (∫ y, w417289 y * w142498 (α y)) + 2 * (∫ y, w863139 y * ‖t y‖ ^ 2) + ∫ y, e y * S y := by
      rw [integral_add w528799 w958087, integral_add w939974 w813573, integral_const_mul]
    have := hW'.trans (h2.trans w180622.le)
    linarith
  have w452441 : ∀ y, 0 ≤ w292380 w190294 y (α y) * e y - w417289 y * w142498 (α y) := fun y => by
    linarith [(w565278 y).1, (w565278 y).2]
  have w971312 : ∫⁻ y, ENNReal.ofReal (‖t y‖ ^ 2 * Real.exp (-(φ y - 2 * ψ y))) =
      ENNReal.ofReal (∫ y, w863139 y * ‖t y‖ ^ 2) := by
    rw [ofReal_integral_eq_lintegral_ofReal w546699 (Eventually.of_forall fun y => by positivity)]
    refine lintegral_congr fun y => ?_
    by_cases hy : y ∈ C
    · simp only [w261015, w103759 y hy, w536362 y hy]
      ring_nf
    · simp [w763924 y hy]
  have w453590 : (∑ j, ∑ k, ∫⁻ y, ENNReal.ofReal (‖γ j k y‖ ^ 2 * Real.exp (-φ y))) / 2 =
      ENNReal.ofReal (∫ y, e y * S y) := by
    rw [ofReal_integral_eq_lintegral_ofReal w958087 (Eventually.of_forall fun y => by positivity)]
    have hm : ∀ j k, AEMeasurable (fun y => ENNReal.ofReal (‖γ j k y‖ ^ 2 * e y)) volume := fun j k =>
      (((hγ j k).norm.pow 2).mul w682459.aestronglyMeasurable).aemeasurable.ennreal_ofReal
    have hc : ∀ j k, ∫⁻ y, ENNReal.ofReal (‖γ j k y‖ ^ 2 * Real.exp (-φ y)) =
        ∫⁻ y, ENNReal.ofReal (‖γ j k y‖ ^ 2 * e y) := fun j k => lintegral_congr fun y => by
      by_cases hy : y ∈ C
      · simp only [he, w103759 y hy]
      · simp [w097362 y hy j k]
    simp_rw [hc]
    have w167635 : ∀ y, ENNReal.ofReal (e y * S y) =
        (∑ j, ∑ k, ENNReal.ofReal (‖γ j k y‖ ^ 2 * e y)) * 2⁻¹ := by
      intro y
      have h' : (∑ j, ∑ k, ‖γ j k y‖ ^ 2 * e y) = (∑ j, ∑ k, ‖γ j k y‖ ^ 2) * e y := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ => (Finset.sum_mul _ _ _).symm
      have : e y * S y = (∑ j, ∑ k, ‖γ j k y‖ ^ 2 * e y) / 2 := by
        rw [h']
        simp only [hS']
        ring
      rw [this, ENNReal.ofReal_div_of_pos two_pos, ENNReal.ofReal_sum_of_nonneg
        (fun j _ => Finset.sum_nonneg fun k _ => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le),
        ENNReal.ofReal_ofNat, div_eq_mul_inv]
      congr 1
      exact Finset.sum_congr rfl fun j _ =>
        ENNReal.ofReal_sum_of_nonneg fun k _ => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
    rw [lintegral_congr w167635, lintegral_mul_const' _ _ (by simp), div_eq_mul_inv,
      lintegral_finsetSum' (f := fun j y => ∑ k, ENNReal.ofReal (‖γ j k y‖ ^ 2 * e y)) _
        fun j _ => Finset.aemeasurable_fun_sum _ fun k _ => hm j k]
    congr 1
    exact Finset.sum_congr rfl fun j _ =>
      (lintegral_finsetSum' (f := fun k y => ENNReal.ofReal (‖γ j k y‖ ^ 2 * e y)) _ fun k _ => hm j k).symm
  have w536135 : 0 ≤ ∫ y, w863139 y * ‖t y‖ ^ 2 := integral_nonneg fun y => by positivity
  have w875819 : 0 ≤ ∫ y, e y * S y := integral_nonneg fun y => by positivity
  calc ∫⁻ y, ENNReal.ofReal (w292380 φ₀ y (α y) * Real.exp (-φ y))
      ≤ ∫⁻ y, ENNReal.ofReal (w292380 w190294 y (α y) * e y - w417289 y * w142498 (α y)) :=
        lintegral_mono fun y => ENNReal.ofReal_le_ofReal (by linarith [(w565278 y).1])
    _ = ENNReal.ofReal (∫ y, (w292380 w190294 y (α y) * e y - w417289 y * w142498 (α y))) :=
        (ofReal_integral_eq_lintegral_ofReal (w536918.sub w939974) (Eventually.of_forall w452441)).symm
    _ ≤ ENNReal.ofReal (2 * (∫ y, w863139 y * ‖t y‖ ^ 2) + ∫ y, e y * S y) := ENNReal.ofReal_le_ofReal h3
    _ = 2 * ENNReal.ofReal (∫ y, w863139 y * ‖t y‖ ^ 2) + ENNReal.ofReal (∫ y, e y * S y) := by
        rw [ENNReal.ofReal_add (by positivity) w875819, ENNReal.ofReal_mul (by norm_num)]
        simp
    _ = _ := by rw [w971312, w453590]

end w439130.w772194.w832708
