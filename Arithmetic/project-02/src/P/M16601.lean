import P.M10377

noncomputable section

namespace w439130.w705092.v651840

open w772194 (w566298 w316825 w095509 w823998)

namespace w185630

open Filter Topology Metric
open scoped ContDiff

def v791119 (w : ℂ) : ℝ := Real.smoothTransition (8 * ‖w‖ ^ 2 - 1)

def v452872 (w : ℂ) : ℂ := -((v791119 w : ℂ) * w⁻¹)

lemma w183229 {w : ℂ} (hw : ‖w‖ ^ 2 < 1 / 8) : v791119 w = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

lemma w739276 {w : ℂ} (hw : 1 / 2 ≤ ‖w‖) : v791119 w = 1 :=
  Real.smoothTransition.one_of_one_le (by nlinarith)

lemma w347064 : ContDiff ℝ ∞ v791119 :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.mul (contDiff_norm_sq ℝ)).sub contDiff_const)

lemma w376526 : ContDiff ℝ ∞ v452872 := by
  rw [contDiff_iff_contDiffAt]
  intro w
  by_cases hw : w = 0
  · have hU : IsOpen {u : ℂ | ‖u‖ ^ 2 < 1 / 8} :=
      isOpen_lt (continuous_norm.pow 2) continuous_const
    have hmem : w ∈ {u : ℂ | ‖u‖ ^ 2 < 1 / 8} := by simp [hw]
    have w000881 : (fun _ : ℂ => (0 : ℂ)) =ᶠ[𝓝 w] v452872 := by
      filter_upwards [hU.mem_nhds hmem] with u hu
      simp [v452872, w183229 hu]
    exact contDiffAt_const.congr_of_eventuallyEq w000881.symm
  · have h1 : ContDiffAt ℝ ∞ (fun u : ℂ => (v791119 u : ℂ)) w :=
      (Complex.ofRealCLM.contDiff.comp w347064).contDiffAt
    have h2 : ContDiffAt ℝ ∞ (fun u : ℂ => u⁻¹) w := contDiffAt_inv ℝ hw
    exact (h1.mul h2).neg

lemma w549343 (ε : ℝ) : ContDiff ℝ ∞ (fun z : ℂ => ε⁻¹ • v452872 (ε⁻¹ • z)) :=
  (w376526.comp (contDiff_const_smul ε⁻¹)).const_smul ε⁻¹

lemma w485521 (w : ℂ) : 1 + w * v452872 w = ((1 - v791119 w : ℝ) : ℂ) := by
  by_cases hw : w = 0
  · subst hw
    have : v791119 0 = 0 := w183229 (by simp)
    simp [v452872, this]
  · simp only [v452872]
    have : w * -((v791119 w : ℂ) * w⁻¹) = -(v791119 w : ℂ) := by field_simp
    rw [this]; push_cast; ring

lemma w403533 {w : ℂ} (hw : 1 / 2 < ‖w‖) : w772194.w117638 v452872 w 1 = 0 := by
  have hw0 : w ≠ 0 := by intro h; simp [h] at hw; linarith
  have hU : IsOpen {u : ℂ | 1 / 2 < ‖u‖} := isOpen_lt continuous_const continuous_norm
  have w000881 : v452872 =ᶠ[𝓝 w] fun u => -u⁻¹ := by
    filter_upwards [hU.mem_nhds hw] with u hu
    simp [v452872, w739276 (le_of_lt hu)]
  have hd : HasFDerivAt (𝕜 := ℝ) (fun u : ℂ => -u⁻¹)
      ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (-(-(w ^ 2)⁻¹))).restrictScalars ℝ) w :=
    ((hasDerivAt_inv hw0).neg).hasFDerivAt.restrictScalars ℝ
  rw [w772194.w117638, w000881.fderiv_eq, hd.fderiv]
  simp
  ring_nf
  simp [Complex.I_sq]

lemma w088369 : ∃ B : ℝ, 0 ≤ B ∧ ∀ w, ‖w772194.w117638 v452872 w 1‖ ≤ B := by
  have hc : Continuous fun w => fderiv ℝ v452872 w :=
    w376526.continuous_fderiv (by simp)
  have hg : Continuous fun w => w772194.w117638 v452872 w 1 := by
    unfold w772194.w117638
    fun_prop
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hg.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun w => ?_⟩
  by_cases hw : ‖w‖ ≤ 1
  · exact (hC w (by simpa using hw)).trans (le_max_left _ _)
  · rw [w403533 (by linarith)]; simp

end w185630

theorem w185630 : w574815 := by
  intro _
  obtain ⟨B, hB0, hB⟩ := v651840.w185630.w088369
  refine ⟨B, fun ε hε => ⟨fun z => ε⁻¹ • v651840.w185630.v452872 (ε⁻¹ • z), ?_, fun z => ?_⟩⟩
  · exact v651840.w185630.w549343 ε
  have key : 1 + z * (ε⁻¹ • v651840.w185630.v452872 (ε⁻¹ • z))
      = ((1 - v651840.w185630.v791119 (ε⁻¹ • z) : ℝ) : ℂ) := by
    rw [mul_smul_comm, ← smul_mul_assoc, v651840.w185630.w485521]
  have hm := (v651840.w185630.w376526.differentiable (by simp) (ε⁻¹ • z)).hasFDerivAt
  have hi : HasFDerivAt (fun x : ℂ => ε⁻¹ • x) (ε⁻¹ • ContinuousLinearMap.id ℝ ℂ) z :=
    (hasFDerivAt_id z).const_smul ε⁻¹
  have hh : HasFDerivAt (fun z => ε⁻¹ • v651840.w185630.v452872 (ε⁻¹ • z))
      (ε⁻¹ • (fderiv ℝ v651840.w185630.v452872 (ε⁻¹ • z)).comp
        (ε⁻¹ • ContinuousLinearMap.id ℝ ℂ)) z :=
    (hm.comp z hi).const_smul ε⁻¹
  have hd : w772194.w117638 (fun z => ε⁻¹ • v651840.w185630.v452872 (ε⁻¹ • z)) z 1
      = ((ε⁻¹) ^ 2 : ℝ) • w772194.w117638 v651840.w185630.v452872 (ε⁻¹ • z) 1 := by
    rw [w772194.w117638, w772194.w117638, hh.fderiv]
    simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply, map_smul]
    simp only [Complex.real_smul]
    push_cast
    ring
  refine ⟨?_, ?_, fun hz => ?_⟩
  · rw [key, Complex.norm_real, Real.norm_eq_abs, abs_le]
    have h0 := Real.smoothTransition.nonneg (8 * ‖ε⁻¹ • z‖ ^ 2 - 1)
    have h1 := Real.smoothTransition.le_one (8 * ‖ε⁻¹ • z‖ ^ 2 - 1)
    simp only [v651840.w185630.v791119]
    constructor <;> linarith
  · rw [hd, norm_smul, Real.norm_of_nonneg (by positivity)]
    calc (ε⁻¹) ^ 2 * ‖w772194.w117638 v651840.w185630.v452872 (ε⁻¹ • z) 1‖ ≤ (ε⁻¹) ^ 2 * B := by
          gcongr; exact hB _
      _ = B / ε ^ 2 := by field_simp
  · rw [key, v651840.w185630.w739276]
    · simp
    · rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      rw [le_inv_mul_iff₀ hε]
      linarith

end w439130.w705092.v651840
