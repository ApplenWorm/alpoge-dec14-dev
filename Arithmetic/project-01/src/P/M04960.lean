import P.M11240

noncomputable section

open MeasureTheory Metric Set Filter Topology Complex
open scoped ContDiff

namespace w439130.w772194.w617419

theorem w358572 (n : ℕ) : ∃ χ : v506607 n → ℝ, ∃ δ > (0 : ℝ), ∃ K : ℝ, ContDiff ℝ ∞ χ ∧
    (∀ z, χ z ∈ Icc (0 : ℝ) 1) ∧ (∀ z ∈ ball 0 δ, χ z = 1) ∧ tsupport χ ⊆ closedBall 0 (1 / 2) ∧
    ∀ z, ‖fderiv ℝ χ z‖ ≤ K := by
  let φ : ContDiffBump (0 : ℝ) := ⟨1 / 16, 1 / 4, by norm_num, by norm_num⟩
  let χ : v506607 n → ℝ := fun z => ∏ j, φ (‖z j‖ ^ 2)
  have hsmooth : ContDiff ℝ ∞ χ := by
    apply contDiff_prod
    intro j _
    exact φ.contDiff.comp ((contDiff_norm_sq ℝ).comp (contDiff_apply ℝ ℂ j))
  have hsupp : Function.support χ ⊆ ball (0 : v506607 n) (1 / 2) := by
    intro z hz
    rw [mem_ball_zero_iff, pi_norm_lt_iff (by norm_num)]
    intro j
    have h0 : φ (‖z j‖ ^ 2) ≠ 0 := by
      intro h0
      exact hz (Finset.prod_eq_zero (Finset.mem_univ j) h0)
    have hm : ‖z j‖ ^ 2 ∈ ball (0 : ℝ) (1 / 4) := by
      rw [← φ.support_eq]
      exact h0
    rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_of_nonneg (by positivity)] at hm
    nlinarith [norm_nonneg (z j)]
  have w082701 : tsupport χ ⊆ closedBall 0 (1 / 2) :=
    closure_minimal (hsupp.trans ball_subset_closedBall) isClosed_closedBall
  have hcs : HasCompactSupport χ := (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) w082701
  obtain ⟨K, hK⟩ := (hsmooth.continuous_fderiv (by simp)).bounded_above_of_compact_support
    (hcs.fderiv (𝕜 := ℝ))
  refine ⟨χ, 1 / 4, by norm_num, K, hsmooth, fun z => ⟨?_, ?_⟩, fun z hz => ?_, w082701, hK⟩
  · exact Finset.prod_nonneg fun j _ => φ.nonneg
  · exact Finset.prod_le_one₀ (fun j _ => φ.nonneg) fun j _ => φ.le_one
  · apply Finset.prod_eq_one
    intro j _
    apply φ.one_of_mem_closedBall
    rw [mem_closedBall_zero_iff, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hj : ‖z j‖ < 1 / 4 := lt_of_le_of_lt (norm_le_pi_norm z j) (mem_ball_zero_iff.mp hz)
    show ‖z j‖ ^ 2 ≤ 1 / 16
    nlinarith [norm_nonneg (z j)]


theorem w036425 {n : ℕ} {χ : v506607 n → ℝ} {δ K : ℝ} (hχ : ContDiff ℝ ∞ χ)
    (h1 : ∀ z ∈ ball 0 δ, χ z = 1)
    (hsupp : tsupport χ ⊆ closedBall 0 (1 / 2)) (hK : ∀ z, ‖fderiv ℝ χ z‖ ≤ K)
    {H : v506607 n → ℂ} {y : v506607 n} {ρ : ℝ} (hρ : 0 < ρ) (hH : AnalyticOnNhd ℂ H (ball y ρ)) :
    ContDiff ℝ ∞ (fun z => (χ (ρ⁻¹ • (z - y)) : ℂ) * H z) ∧
    HasCompactSupport (fun z => (χ (ρ⁻¹ • (z - y)) : ℂ) * H z) ∧
    tsupport (fun z => (χ (ρ⁻¹ • (z - y)) : ℂ) * H z) ⊆ closedBall y (ρ / 2) ∧
    (∀ z ∈ ball y (δ * ρ), (χ (ρ⁻¹ • (z - y)) : ℂ) * H z = H z) ∧
    ∀ z, w142498 (fun j => w117638 (fun z => (χ (ρ⁻¹ • (z - y)) : ℂ) * H z) z (w984732 j)) ≤
      if δ * ρ ≤ ‖z - y‖ ∧ ‖z - y‖ ≤ ρ / 2 then n * K ^ 2 / ρ ^ 2 * ‖H z‖ ^ 2 else 0 := by
  set c : v506607 n → ℝ := fun z => χ (ρ⁻¹ • (z - y)) with hc
  set g : v506607 n → ℂ := fun z => (c z : ℂ) * H z with hg
  have hnorm : ∀ z, ‖ρ⁻¹ • (z - y)‖ = ‖z - y‖ / ρ := by
    intro z
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hρ, inv_mul_eq_div]
  have w313712 : ∀ z ∈ ball y (δ * ρ), c z = 1 := by
    intro z hz
    apply h1
    rw [mem_ball_zero_iff, hnorm, div_lt_iff₀ hρ]
    exact mem_ball_iff_norm.mp hz
  have w021821 : Function.support g ⊆ closedBall y (ρ / 2) := by
    intro z hz
    have hcz : c z ≠ 0 := by
      intro h0
      apply hz
      simp [hg, h0]
    have hm : ρ⁻¹ • (z - y) ∈ closedBall (0 : v506607 n) (1 / 2) := hsupp (subset_tsupport _ hcz)
    rw [mem_closedBall_zero_iff, hnorm, div_le_iff₀ hρ] at hm
    rw [mem_closedBall_iff_norm]
    linarith
  have w895038 : tsupport g ⊆ closedBall y (ρ / 2) := closure_minimal w021821 isClosed_closedBall
  have hcs : HasCompactSupport g := (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) w895038
  have w579418 : ∀ z, ρ / 2 < ‖z - y‖ → g =ᶠ[𝓝 z] 0 := by
    intro z hz
    apply notMem_tsupport_iff_eventuallyEq.mp
    intro hm
    have := w895038 hm
    rw [mem_closedBall_iff_norm] at this
    linarith
  have hcd : ∀ z, HasFDerivAt c ((fderiv ℝ χ (ρ⁻¹ • (z - y))).comp
      (ρ⁻¹ • ContinuousLinearMap.id ℝ (v506607 n))) z := by
    intro z
    have w860464 : HasFDerivAt (fun z : v506607 n => ρ⁻¹ • (z - y)) (ρ⁻¹ • ContinuousLinearMap.id ℝ (v506607 n)) z :=
      ((hasFDerivAt_id z).sub_const y).const_smul ρ⁻¹
    exact (hχ.differentiable (by simp) _).hasFDerivAt.comp z w860464
  have w623609 : ∀ z v, |fderiv ℝ c z v| ≤ K / ρ * ‖v‖ := by
    intro z v
    rw [(hcd z).fderiv, ContinuousLinearMap.comp_apply, smul_apply,
      ContinuousLinearMap.id_apply, ← Real.norm_eq_abs]
    calc ‖fderiv ℝ χ (ρ⁻¹ • (z - y)) (ρ⁻¹ • v)‖ ≤ ‖fderiv ℝ χ (ρ⁻¹ • (z - y))‖ * ‖ρ⁻¹ • v‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ K * (ρ⁻¹ * ‖v‖) := by
          rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hρ]
          exact mul_le_mul_of_nonneg_right (hK _) (by positivity)
      _ = K / ρ * ‖v‖ := by ring
  have w365541 : ∀ z ∈ ball y ρ, ∀ v, w117638 g z v =
      H z * (((fderiv ℝ c z v : ℝ) : ℂ) + I * ((fderiv ℝ c z (I • v) : ℝ) : ℂ)) / 2 := by
    intro z hz v
    have w830699 : HasFDerivAt H ((fderiv ℂ H z).restrictScalars ℝ) z :=
      ((hH z hz).differentiableAt.hasFDerivAt).restrictScalars ℝ
    have hcc : HasFDerivAt (fun z => ((c z : ℝ) : ℂ)) (ofRealCLM.comp (fderiv ℝ c z)) z :=
      ofRealCLM.hasFDerivAt.comp z ((hcd z).differentiableAt.hasFDerivAt)
    have hgd := hcc.mul w830699
    have hfd : fderiv ℝ g z = ((c z : ℝ) : ℂ) • (fderiv ℂ H z).restrictScalars ℝ +
        H z • ofRealCLM.comp (fderiv ℝ c z) := hgd.fderiv
    simp only [w117638, hfd, add_apply, smul_apply, smul_eq_mul,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars', map_smul, ofRealCLM_apply]
    linear_combination (((c z : ℝ) : ℂ) * fderiv ℂ H z v / 2) * I_mul_I
  have w441784 : ∀ z, ρ / 2 < ‖z - y‖ → ∀ v, w117638 g z v = 0 := by
    intro z hz v
    have : fderiv ℝ g z = 0 := by
      rw [(w579418 z hz).fderiv_eq]
      exact fderiv_const_apply 0
    simp [w117638, this]
  refine ⟨?_, hcs, w895038, fun z hz => by
    show ((c z : ℝ) : ℂ) * H z = H z
    rw [w313712 z hz]
    simp, fun z => ?_⟩
  · rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hz : z ∈ ball y ρ
    · have w837062 : ContDiffAt ℝ ∞ H z := ((hH z hz).contDiffAt).restrict_scalars ℝ
      have hc' : ContDiffAt ℝ ∞ (fun z => ((c z : ℝ) : ℂ)) z :=
        (ofRealCLM.contDiff.comp (hχ.comp ((contDiff_id.sub contDiff_const).const_smul ρ⁻¹))).contDiffAt
      exact hc'.mul w837062
    · have : ρ / 2 < ‖z - y‖ := by
        rw [mem_ball_iff_norm, not_lt] at hz
        linarith
      exact contDiffAt_const.congr_of_eventuallyEq (w579418 z this)
  · have w724563 : ∀ f : Fin n → ℂ, (∀ j, f j = 0) → w142498 f = 0 := by
      intro f hf
      simp [w142498, hf]
    by_cases hout : ρ / 2 < ‖z - y‖
    · rw [w724563 _ fun j => w441784 z hout _]
      split_ifs <;> [positivity; exact le_rfl]
    have w660186 : z ∈ ball y ρ := by
      rw [mem_ball_iff_norm]
      linarith
    by_cases w359813 : ‖z - y‖ < δ * ρ
    · have hc0 : fderiv ℝ c z = 0 := by
        have : c =ᶠ[𝓝 z] fun _ => 1 :=
          Filter.eventually_of_mem (isOpen_ball.mem_nhds (mem_ball_iff_norm.mpr w359813)) w313712
        rw [this.fderiv_eq]
        exact fderiv_const_apply 1
      rw [w724563 _ fun j => by rw [w365541 z w660186, hc0]; simp]
      split_ifs <;> [positivity; exact le_rfl]
    simp only [not_lt.mp w359813, not_lt.mp hout, and_self, ↓reduceIte]
    have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK 0)
    have hj : ∀ j, ‖w117638 g z (w984732 j)‖ ≤ ‖H z‖ * (K / ρ) := by
      intro j
      have hax : ‖(w984732 j : v506607 n)‖ ≤ 1 := by
        refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => ?_
        by_cases hij : i = j
        · subst hij
          simp [w984732]
        · simp [w984732, hij]
      rw [w365541 z w660186, norm_div, norm_mul, Complex.norm_two]
      have h2 : ‖((fderiv ℝ c z (w984732 j) : ℝ) : ℂ) + I * ((fderiv ℝ c z (I • w984732 j) : ℝ) : ℂ)‖ ≤
          K / ρ * ‖(w984732 j : v506607 n)‖ + K / ρ * ‖I • (w984732 j : v506607 n)‖ := by
        refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
        · rw [Complex.norm_real, Real.norm_eq_abs]
          exact w623609 z _
        · rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
          exact w623609 z _
      rw [norm_smul, Complex.norm_I, one_mul] at h2
      have w112004 : 0 ≤ K / ρ := div_nonneg hK0 hρ.le
      have h3 : K / ρ * ‖(w984732 j : v506607 n)‖ ≤ K / ρ := by
        simpa using mul_le_mul_of_nonneg_left hax w112004
      calc ‖H z‖ * ‖((fderiv ℝ c z (w984732 j) : ℝ) : ℂ) + I * ((fderiv ℝ c z (I • w984732 j) : ℝ) : ℂ)‖ / 2
          ≤ ‖H z‖ * (K / ρ + K / ρ) / 2 := by gcongr; linarith
        _ = ‖H z‖ * (K / ρ) := by ring
    calc w142498 (fun j => w117638 g z (w984732 j)) = ∑ j : Fin n, ‖w117638 g z (w984732 j)‖ ^ 2 := rfl
      _ ≤ ∑ _j : Fin n, (‖H z‖ * (K / ρ)) ^ 2 := by
          gcongr with j
          exact hj j
      _ = n * K ^ 2 / ρ ^ 2 * ‖H z‖ ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp

end w439130.w772194.w617419
