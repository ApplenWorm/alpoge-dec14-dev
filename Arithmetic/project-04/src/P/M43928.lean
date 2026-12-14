import P.M73725

open Metric Set Complex Real
open scoped ComplexConjugate Matrix

namespace w439130.w772194.w438592.w813177.w763546

private lemma w018177 {z : ℂ} (hz : z ∈ sphere (0 : ℂ) 1) : conj z = z⁻¹ := by
  rw [mem_sphere_zero_iff_norm] at hz
  rw [Complex.inv_def, Complex.normSq_eq_norm_sq, hz]
  simp

private lemma w371666 {f g : ℂ → ℂ}
    (hfg : ∀ z ∈ sphere (0 : ℂ) 1, f z = conj (g z)) :
    (∮ z in C(0, 1), f z) = -conj (∮ z in C(0, 1), (z ^ 2)⁻¹ • g z) := by
  rw [circleIntegral.integral_congr zero_le_one hfg]
  simp only [circleIntegral, deriv_circleMap, smul_eq_mul]
  rw [← intervalIntegral.intervalIntegral_conj, ← intervalIntegral.integral_neg]
  congr 1
  ext θ
  have hs : circleMap 0 1 θ ∈ sphere (0 : ℂ) 1 := circleMap_mem_sphere _ zero_le_one _
  have hce := w018177 hs
  have w713276 : circleMap 0 1 θ ≠ 0 := ne_zero_of_mem_sphere one_ne_zero ⟨_, hs⟩
  simp only [map_mul, map_inv₀, map_pow, conj_I, hce]
  field_simp

private lemma w307303 {w : ℂ → ℂ} {r R : ℝ} (hr : r < 1) (hR : 1 < R)
    (hw : DifferentiableOn ℂ w {z : ℂ | r < ‖z‖ ∧ ‖z‖ < R})
    (w639332 : ∀ n : ℕ, (∮ z in C(0, 1), (z ^ (n + 1))⁻¹ • w z) = 0) :
    ∃ y : ℂ → ℂ, DifferentiableOn ℂ y (ball 0 (1 / max r (1 / 2))) ∧ y 0 = 0 ∧
      ∀ z ∈ sphere (0 : ℂ) 1, w z = conj (y z) := by
  set r₀ := max r (1 / 2) with hr₀
  have w937546 : 0 < r₀ := lt_max_of_lt_right (by norm_num)
  have hr₀r : r ≤ r₀ := le_max_left _ _
  have w160203 : r₀ < 1 := max_lt hr (by norm_num)
  have w157310 : 0 < R := zero_lt_one.trans hR
  set y₀ : ℂ → ℂ := fun z => conj (w (conj z)⁻¹) with hy₀
  have w238057 : DifferentiableOn ℂ y₀ {z : ℂ | 1 / R < ‖z‖ ∧ ‖z‖ < 1 / r₀} := by
    intro z hz
    have hzpos : 0 < ‖z‖ := (one_div_pos.2 w157310).trans hz.1
    have w333658 : z ≠ 0 := norm_pos_iff.1 hzpos
    have hmem : conj z⁻¹ ∈ {z : ℂ | r < ‖z‖ ∧ ‖z‖ < R} := by
      have hn : ‖conj z⁻¹‖ = ‖z‖⁻¹ := by rw [Complex.norm_conj, norm_inv]
      refine ⟨?_, ?_⟩
      · rw [hn]
        have : r₀ < ‖z‖⁻¹ := by
          rw [lt_inv_comm₀ w937546 hzpos, ← one_div]; exact hz.2
        exact hr₀r.trans_lt this
      · rw [hn, inv_lt_comm₀ hzpos w157310, ← one_div]; exact hz.1
    have hopen : IsOpen {z : ℂ | r < ‖z‖ ∧ ‖z‖ < R} :=
      (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
    have w721472 : DifferentiableAt ℂ w (conj z⁻¹) := hw.differentiableAt (hopen.mem_nhds hmem)
    have h1 : DifferentiableAt ℂ (conj ∘ w ∘ conj) z⁻¹ := by
      simpa using w721472.conj_conj
    have h2 : DifferentiableAt ℂ (fun z : ℂ => (conj ∘ w ∘ conj) z⁻¹) z :=
      h1.comp z (differentiableAt_inv w333658)
    have heq : (fun z : ℂ => (conj ∘ w ∘ conj) z⁻¹) = y₀ := by
      funext x; simp [hy₀, map_inv₀]
    rw [heq] at h2
    exact h2.differentiableWithinAt
  have hint : ∀ n : ℕ, (∮ z in C(0, 1), z ^ n • y₀ z) = 0 := by
    intro n
    rw [w371666 (g := fun z => conj z ^ n * w z)]
    · have : (∮ z in C(0, 1), (z ^ 2)⁻¹ • (conj z ^ n * w z)) =
          ∮ z in C(0, 1), (z ^ (n + 1 + 1))⁻¹ • w z := by
        refine circleIntegral.integral_congr zero_le_one fun z hz => ?_
        have hce := w018177 hz
        have w713276 : z ≠ 0 := ne_zero_of_mem_sphere one_ne_zero ⟨_, hz⟩
        have h1 : z ^ n * z⁻¹ ^ n = 1 := by rw [← mul_pow, mul_inv_cancel₀ w713276, one_pow]
        simp only [smul_eq_mul, hce]
        field_simp
        linear_combination (z ^ 2 * w z) * h1
      rw [this, w639332 (n + 1), map_zero, neg_zero]
    · intro z hz
      have hce := w018177 hz
      simp only [hy₀, smul_eq_mul, map_mul, map_pow, conj_conj]
      rw [hce, inv_inv]
  obtain ⟨F, w995398, w839783⟩ := w169041.w207006 (F := y₀)
    (r := 1 / R) (R := 1 / r₀) ((div_lt_one w157310).2 hR)
    (by rw [lt_div_iff₀ w937546]; linarith) w238057 hint
  have hsub : sphere (0 : ℂ) 1 ⊆ {z : ℂ | 1 / R < ‖z‖ ∧ ‖z‖ < 1 / r₀} := by
    intro z hz
    rw [mem_sphere_zero_iff_norm] at hz
    rw [mem_ofPred_eq, hz]
    exact ⟨(div_lt_one w157310).2 hR, by rw [lt_div_iff₀ w937546]; linarith⟩
  have w645889 : ∀ z ∈ sphere (0 : ℂ) 1, w z = conj (F z) := by
    intro z hz
    rw [w839783 (hsub hz), hy₀]
    simp only [conj_conj, w018177 hz, inv_inv]
  refine ⟨F, w995398, ?_, w645889⟩
  have w005232 : closedBall (0 : ℂ) 1 ⊆ ball 0 (1 / r₀) := by
    apply closedBall_subset_ball
    rw [lt_div_iff₀ w937546]; linarith
  have hC := (w995398.mono w005232).circleIntegral_sub_inv_smul (c := 0) (R := 1)
    (mem_ball_self zero_lt_one)
  rw [w371666 (g := fun z => z * w z)] at hC
  · have : (∮ z in C(0, 1), (z ^ 2)⁻¹ • (z * w z)) = ∮ z in C(0, 1), (z ^ (0 + 1))⁻¹ • w z := by
      refine circleIntegral.integral_congr zero_le_one fun z hz => ?_
      have w713276 : z ≠ 0 := ne_zero_of_mem_sphere one_ne_zero ⟨_, hz⟩
      simp only [smul_eq_mul]
      field_simp
      ring
    rw [this, w639332 0, map_zero, neg_zero] at hC
    exact (smul_eq_zero.1 hC.symm).resolve_left two_pi_I_ne_zero
  · intro z hz
    rw [w645889 z hz, sub_zero, smul_eq_mul, map_mul, conj_conj, w018177 hz]

private lemma w185079 {k : ℕ} {f : ℂ → Fin k → Fin k → ℂ}
    (hf : CircleIntegrable f 0 1) (i j : Fin k) :
    (∮ z in C(0, 1), f z) i j = ∮ z in C(0, 1), f z i j := by
  let L : (Fin k → Fin k → ℂ) →L[ℂ] ℂ :=
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin k => ℂ) j).comp
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin k => Fin k → ℂ) i)
  have h := L.intervalIntegral_comp_comm hf.out
  simp only [circleIntegral]
  simpa [L] using h.symm

theorem w349951 {k : ℕ} {W : ℂ → Fin k → Fin k → ℂ} {r R : ℝ} (hr : r < 1) (hR : 1 < R)
    (hW : DifferentiableOn ℂ W {z : ℂ | r < ‖z‖ ∧ ‖z‖ < R})
    (w639332 : ∀ n : ℕ, (∮ z in C(0, 1), (z ^ (n + 1))⁻¹ • W z) = 0) :
    ∃ R' : ℝ, 1 < R' ∧ ∃ Y : ℂ → Fin k → Fin k → ℂ, DifferentiableOn ℂ Y (ball 0 R') ∧ Y 0 = 0 ∧
      ∀ z ∈ sphere (0 : ℂ) 1, Matrix.of (W z) = (Matrix.of (Y z))ᴴ := by
  have w825584 : sphere (0 : ℂ) 1 ⊆ {z : ℂ | r < ‖z‖ ∧ ‖z‖ < R} := by
    intro z hz
    rw [mem_sphere_zero_iff_norm] at hz
    rw [mem_ofPred_eq, hz]; exact ⟨hr, hR⟩
  have hentry : ∀ i j : Fin k, ∃ y : ℂ → ℂ, DifferentiableOn ℂ y (ball 0 (1 / max r (1 / 2))) ∧
      y 0 = 0 ∧ ∀ z ∈ sphere (0 : ℂ) 1, W z i j = conj (y z) := by
    intro i j
    refine w307303 hr hR ?_ fun n => ?_
    · exact differentiableOn_pi.1 (differentiableOn_pi.1 hW i) j
    · have hc : ContinuousOn (fun z : ℂ => (z ^ (n + 1))⁻¹ • W z) (sphere 0 1) := by
        refine ContinuousOn.smul (f := fun z : ℂ => (z ^ (n + 1))⁻¹) (g := W) ?_
          (hW.continuousOn.mono w825584)
        exact (continuousOn_pow _).inv₀ fun z hz =>
          pow_ne_zero _ (ne_zero_of_mem_sphere one_ne_zero ⟨_, hz⟩)
      have := w185079 (hc.circleIntegrable zero_le_one) i j
      rw [w639332 n] at this
      simpa using this.symm
  choose y w590547 hy0 hyc using hentry
  refine ⟨1 / max r (1 / 2), ?_, fun z a b => y b a z, ?_, ?_, ?_⟩
  · rw [lt_div_iff₀ (lt_max_of_lt_right (by norm_num))]
    simpa using max_lt hr (by norm_num : (1 : ℝ) / 2 < 1)
  · exact differentiableOn_pi.2 fun a => differentiableOn_pi.2 fun b => w590547 b a
  · funext a b; exact hy0 b a
  · intro z hz
    ext i j
    simp [Matrix.conjTranspose_apply, hyc i j z hz]

end w439130.w772194.w438592.w813177.w763546
