module
public import P.M92674
public import P.M27299
public import P.M08146

@[expose] public section

namespace w387988

open UpperHalfPlane Real Complex Filter Topology
open scoped MatrixGroups

private lemma w773130 (τ : ℍ) : w949631 (ofComplex (τ : ℂ)) = w949631 τ := by
  rw [ofComplex_apply]

private lemma w772579 :
    AnalyticOnNhd ℂ (fun z : ℂ => w949631 (ofComplex z)) {z : ℂ | 0 < z.im} := by
  refine DifferentiableOn.analyticOnNhd (fun z hz => ?_) isOpen_upperHalfPlaneSet
  exact (w103145 ⟨z, hz⟩).differentiableAt.differentiableWithinAt

private lemma w431026 (r : ℝ) : ∃ τ : ℍ, r < log⁺ ‖w949631 τ‖ := by
  set t : ℝ := max 1 (|r| + 101) with ht
  have w038255 : 1 ≤ t := le_max_left _ _
  have w342257 : |r| + 101 ≤ t := le_max_right _ _
  have hpos : 0 < (Complex.I * t).im := by simp; linarith
  let τ : ℍ := ⟨Complex.I * t, hpos⟩
  have hfd : τ ∈ ModularGroup.fd := by
    refine ⟨?_, ?_⟩
    · change 1 ≤ normSq (Complex.I * t)
      rw [normSq_mul, normSq_I, normSq_ofReal]
      nlinarith
    · change |(Complex.I * t).re| ≤ 1 / 2
      simp
  have w588651 : τ.im = t := by
    change (Complex.I * t).im = t
    simp
  have h := w595247 τ hfd
  rw [w588651] at h
  have hπ : 1 ≤ 2 * π := by linarith [pi_gt_three]
  refine ⟨τ, ?_⟩
  have h1 := (abs_le.1 h).1
  have h2 : t ≤ 2 * π * t := by nlinarith
  linarith [le_abs_self r]

private lemma w675307 : IsOpen (Set.range w949631) := by
  have hU : IsPreconnected {z : ℂ | 0 < z.im} :=
    (convex_halfSpace_im_gt 0).isPreconnected
  rcases w772579.is_constant_or_isOpen hU with ⟨w, hw⟩ | h
  · exfalso
    obtain ⟨τ, hτ⟩ := w431026 (log⁺ ‖w‖)
    have := hw τ τ.im_pos
    rw [w773130] at this
    rw [this] at hτ
    exact lt_irrefl _ hτ
  · have himage : (fun z : ℂ => w949631 (ofComplex z)) '' {z : ℂ | 0 < z.im} = Set.range w949631 := by
      ext w
      constructor
      · rintro ⟨z, -, rfl⟩
        exact ⟨_, rfl⟩
      · rintro ⟨τ, rfl⟩
        exact ⟨τ, τ.im_pos, w773130 τ⟩
    rw [← himage]
    exact h _ subset_rfl isOpen_upperHalfPlaneSet
private lemma w611108 : IsClosed (Set.range w949631) := by
  refine isClosed_of_closure_subset fun w hw => ?_
  obtain ⟨x, hxS, hxw⟩ := mem_closure_iff_seq_limit.1 hw
  choose τ hτ using hxS
  choose g hg using fun n => ModularGroup.exists_smul_mem_fd (τ n)
  set σ : ℕ → ℍ := fun n => g n • τ n with hσ
  have w507174 : ∀ n, w949631 (σ n) = x n := fun n => by rw [hσ, w340991, hτ]
  obtain ⟨B, hB⟩ := hxw.norm.bddAbove_range
  have hxB : ∀ n, ‖x n‖ ≤ B := fun n => hB ⟨n, rfl⟩
  set C : ℝ := log⁺ B + 100 with hC
  have w819175 : 0 ≤ C := by have := posLog_nonneg (x := B); linarith
  have hπ : 1 ≤ 2 * π := by linarith [pi_gt_three]
  have him_le : ∀ n, (σ n).im ≤ C := fun n => by
    have h := (abs_le.1 (w595247 (σ n) (hg n))).1
    have w463900 : log⁺ ‖w949631 (σ n)‖ ≤ log⁺ B := by
      rw [w507174]
      exact posLog_le_posLog (by linarith [norm_nonneg (x n)]) (hxB n)
    have hpos := (σ n).im_pos
    have h2 : (σ n).im ≤ 2 * π * (σ n).im := by nlinarith
    linarith
  have him_ge : ∀ n, 1 / 2 ≤ (σ n).im := fun n => by
    have h := ModularGroup.three_le_four_mul_im_sq_of_mem_fd (hg n)
    have hpos := (σ n).im_pos
    nlinarith
  have hmem : ∀ n, (σ n : ℂ) ∈ Metric.closedBall (0 : ℂ) (1 / 2 + C) := fun n => by
    rw [mem_closedBall_zero_iff]
    refine (norm_le_abs_re_add_abs_im _).trans ?_
    have w795422 := (hg n).2
    have w048289 : |(σ n : ℂ).re| ≤ 1 / 2 := w795422
    have w863614 : |(σ n : ℂ).im| ≤ C := by
      change |(σ n).im| ≤ C
      rw [abs_of_pos (σ n).im_pos]
      exact him_le n
    linarith
  obtain ⟨a, -, φ, hφ, hlim⟩ := tendsto_subseq_of_bounded Metric.isBounded_closedBall hmem
  have ha : 1 / 2 ≤ a.im :=
    ge_of_tendsto ((Complex.continuous_im.tendsto a).comp hlim)
      (Eventually.of_forall fun n => him_ge (φ n))
  let τ₀ : ℍ := ⟨a, by linarith⟩
  have h₁ : Tendsto (fun n => w949631 (σ (φ n))) atTop (𝓝 (w949631 τ₀)) := by
    have hc := (w103145 τ₀).continuousAt.tendsto.comp hlim
    simpa only [Function.comp_def, w773130] using hc
  have h₂ : Tendsto (fun n => w949631 (σ (φ n))) atTop (𝓝 w) := by
    simpa only [Function.comp_def, w507174] using hxw.comp hφ.tendsto_atTop
  exact ⟨τ₀, tendsto_nhds_unique h₁ h₂⟩

theorem w186510 : Function.Surjective w949631 :=
  Set.range_eq_univ.1 (IsClopen.eq_univ ⟨w611108, w675307⟩
    (Set.range_nonempty w949631))

end w387988
