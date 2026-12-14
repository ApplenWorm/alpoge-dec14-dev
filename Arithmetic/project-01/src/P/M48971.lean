import P.M69551

open Metric Set Filter Topology
open scoped Matrix ComplexOrder

namespace w439130.w772194.w438592.w813177.w260262

open w439130.w772194.w438592.w813177.w461547

private lemma w104242 {k : ℕ} {A : Matrix (Fin k) (Fin k) ℂ}
    (hA : A.PosDef) : ∃ N : Matrix (Fin k) (Fin k) ℂ, Nᴴ * N = A := by
  set U : Matrix (Fin k) (Fin k) ℂ := (hA.1.eigenvectorUnitary : Matrix (Fin k) (Fin k) ℂ)
  set d : Matrix (Fin k) (Fin k) ℂ :=
    Matrix.diagonal (fun i => ((Real.sqrt (hA.1.eigenvalues i) : ℝ) : ℂ))
  refine ⟨d * star U, ?_⟩
  have hd : dᴴ = d := by simp [d, Matrix.diagonal_conjTranspose]
  have w223204 : d * d = Matrix.diagonal (RCLike.ofReal ∘ hA.1.eigenvalues) := by
    simp only [d, Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    simp only [Function.comp_apply]
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hA.eigenvalues_pos i).le]
    rfl
  conv_rhs => rw [hA.1.spectral_theorem]
  rw [Matrix.conjTranspose_mul, hd, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_conjTranspose]
  simp only [Unitary.conjStarAlgAut_apply, U, ← w223204, Matrix.mul_assoc, Matrix.star_eq_conjTranspose]

theorem w562322 {k : ℕ} {H V Y : ℂ → Fin k → Fin k → ℂ} {R c : ℝ}
    (hR : 1 < R) (hc : 0 < c)
    (hH : ∀ z ∈ sphere (0 : ℂ) 1, (Matrix.of (H z)).PosDef)
    (hV : DifferentiableOn ℂ V (ball 0 R)) (hY : DifferentiableOn ℂ Y (ball 0 R)) (w597482 : Y 0 = 0)
    (heq : ∀ z ∈ sphere (0 : ℂ) 1,
      (c : ℂ) • (Matrix.of (H z) * Matrix.of (V z)) = 1 + (Matrix.of (Y z))ᴴ) :
    ∃ U : ℂ → Fin k → Fin k → ℂ, AnalyticOnNhd ℂ U (closedBall 0 1) ∧
      (∀ z ∈ closedBall (0 : ℂ) 1, (Matrix.of (U z)).det ≠ 0) ∧
      ∀ z ∈ sphere (0 : ℂ) 1, (Matrix.of (U z))ᴴ * Matrix.of (U z) = Matrix.of (H z) := by
  classical
  have w790689 : ∀ i j, DifferentiableOn ℂ (fun z => V z i j) (ball 0 R) := fun i j =>
    differentiableOn_pi.1 (differentiableOn_pi.1 hV i) j
  have w356727 : ∀ i j, DifferentiableOn ℂ (fun z => Y z i j) (ball 0 R) := fun i j =>
    differentiableOn_pi.1 (differentiableOn_pi.1 hY i) j
  set P : ℂ → Fin k → Fin k → ℂ := fun z i j => ((1 + Matrix.of (Y z)) * Matrix.of (V z)) i j
    with w799076
  have w022361 : ∀ z, Matrix.of (P z) = (1 + Matrix.of (Y z)) * Matrix.of (V z) := fun z => rfl
  have hP : DifferentiableOn ℂ P (ball 0 R) := by
    refine differentiableOn_pi.2 fun i => differentiableOn_pi.2 fun j => ?_
    simp only [w799076, Matrix.mul_apply, Matrix.add_apply, Matrix.of_apply]
    exact DifferentiableOn.fun_sum fun l _ => ((differentiableOn_const _).add (w356727 i l)).mul (w790689 l j)
  have w254445 : ∀ z ∈ sphere (0 : ℂ) 1,
      (c : ℂ) • ((Matrix.of (V z))ᴴ * Matrix.of (H z)) = 1 + Matrix.of (Y z) := by
    intro z hz
    have h := congrArg Matrix.conjTranspose (heq z hz)
    simpa [Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, (hH z hz).1.eq] using h
  have hPc : ∀ z ∈ sphere (0 : ℂ) 1,
      Matrix.of (P z) = (c : ℂ) • ((Matrix.of (V z))ᴴ * Matrix.of (H z) * Matrix.of (V z)) := by
    intro z hz
    rw [w022361, ← w254445 z hz, Matrix.smul_mul]
  have hconst := w059741 hR hP (fun z hz => by
    rw [hPc z hz]
    have h := Matrix.isHermitian_conjTranspose_mul_mul (Matrix.of (V z)) (hH z hz).1
    unfold Matrix.IsHermitian at h ⊢
    rw [Matrix.conjTranspose_smul, h]
    simp)
  set K : Matrix (Fin k) (Fin k) ℂ := Matrix.of (V 0) with w423438
  have hP0 : Matrix.of (P 0) = K := by
    rw [w022361, w597482]
    simp [w423438]
  have hPK : ∀ z ∈ closedBall (0 : ℂ) 1, (1 + Matrix.of (Y z)) * Matrix.of (V z) = K := by
    intro z hz
    rw [← w022361, hconst z hz, hP0]
  have hKc : ∀ z ∈ sphere (0 : ℂ) 1,
      K = (c : ℂ) • ((Matrix.of (V z))ᴴ * Matrix.of (H z) * Matrix.of (V z)) := by
    intro z hz
    rw [← hPc z hz, w022361, hPK z (sphere_subset_closedBall hz)]
  have h1 : (1 : ℂ) ∈ sphere (0 : ℂ) 1 := by simp
  have hcpos : (0 : ℂ) < (c : ℂ) := Complex.zero_lt_real.2 hc
  have hq : ∀ z ∈ sphere (0 : ℂ) 1, ∀ x : Fin k → ℂ, star x ⬝ᵥ (K *ᵥ x) =
      (c : ℂ) * (star (Matrix.of (V z) *ᵥ x) ⬝ᵥ (Matrix.of (H z) *ᵥ (Matrix.of (V z) *ᵥ x))) := by
    intro z hz x
    rw [hKc z hz, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Matrix.star_mulVec,
      ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  have w635329 : K.PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx => ?_
    · have h := Matrix.isHermitian_conjTranspose_mul_mul (Matrix.of (V 1)) (hH 1 h1).1
      unfold Matrix.IsHermitian at h ⊢
      rw [hKc 1 h1, Matrix.conjTranspose_smul, h]
      simp
    by_cases hex : ∃ z ∈ sphere (0 : ℂ) 1, Matrix.of (V z) *ᵥ x ≠ 0
    · obtain ⟨z, hz, hzx⟩ := hex
      rw [hq z hz x]
      exact mul_pos hcpos ((hH z hz).dotProduct_mulVec_pos hzx)
    · push Not at hex
      exfalso
      have w108896 : ∀ z ∈ sphere (0 : ℂ) 1, star x ⬝ᵥ (Matrix.of (Y z) *ᵥ x) = -(star x ⬝ᵥ x) := by
        intro z hz
        have h := congrArg (fun M => M *ᵥ x) (heq z hz)
        simp only [Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, hex z hz, Matrix.mulVec_zero,
          smul_zero, Matrix.add_mulVec, Matrix.one_mulVec] at h
        have h2 : (Matrix.of (Y z))ᴴ *ᵥ x = -x := by
          rw [eq_neg_iff_add_eq_zero, add_comm]; exact h.symm
        have h3 := congrArg star h2
        rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose, star_neg] at h3
        rw [Matrix.dotProduct_mulVec, h3, neg_dotProduct]
      have hfd : DifferentiableOn ℂ (fun z => star x ⬝ᵥ (Matrix.of (Y z) *ᵥ x)) (ball 0 R) := by
        simp only [dotProduct, Matrix.mulVec, Matrix.of_apply]
        exact DifferentiableOn.fun_sum fun i _ => (differentiableOn_const _).mul
          (DifferentiableOn.fun_sum fun j _ => (w356727 i j).mul (differentiableOn_const _))
      have w688553 : ((star x ⬝ᵥ x : ℂ)).im = 0 := by
        simp only [dotProduct, Pi.star_apply, Complex.im_sum]
        refine Finset.sum_eq_zero fun i _ => ?_
        simp only [Complex.star_def, Complex.mul_im, Complex.conj_re, Complex.conj_im]
        ring
      have hc1 := w097707 hR hfd
        (fun z hz => by rw [w108896 z hz, Complex.neg_im, w688553, neg_zero]) 1 (sphere_subset_closedBall h1)
      simp only [w597482, w108896 1 h1] at hc1
      have : star x ⬝ᵥ x = 0 := by
        rw [neg_eq_zero.symm]; simpa using hc1
      exact hx (dotProduct_star_self_eq_zero.1 this)
  have w110566 : K.det ≠ 0 := w635329.det_pos.ne'
  have w557112 : ∀ z ∈ closedBall (0 : ℂ) 1,
      (1 + Matrix.of (Y z)).det ≠ 0 ∧ (Matrix.of (V z)).det ≠ 0 := by
    intro z hz
    have h := congrArg Matrix.det (hPK z hz)
    rw [Matrix.det_mul] at h
    rw [← h] at w110566
    exact ⟨left_ne_zero_of_mul w110566, right_ne_zero_of_mul w110566⟩
  have w702812 : ∀ z ∈ sphere (0 : ℂ) 1, (c : ℂ) • Matrix.of (H z) =
      (1 + Matrix.of (Y z))ᴴ * (K⁻¹ * (1 + Matrix.of (Y z))) := by
    intro z hz
    obtain ⟨hA, hB⟩ := w557112 z (sphere_subset_closedBall hz)
    have e1 : (c : ℂ) • Matrix.of (H z) * Matrix.of (V z) = (1 + Matrix.of (Y z))ᴴ := by
      rw [Matrix.smul_mul, heq z hz, Matrix.conjTranspose_add, Matrix.conjTranspose_one]
    have e2 : K⁻¹ * (1 + Matrix.of (Y z)) = (Matrix.of (V z))⁻¹ := by
      rw [← hPK z (sphere_subset_closedBall hz), Matrix.mul_inv_rev,
        Matrix.nonsing_inv_mul_cancel_right _ _ (isUnit_iff_ne_zero.2 hA)]
    rw [e2, ← e1, Matrix.mul_nonsing_inv_cancel_right _ _ (isUnit_iff_ne_zero.2 hB)]
  obtain ⟨N, hN⟩ := w104242 w635329.inv
  have w870936 : N.det ≠ 0 := by
    intro h0
    have h := congrArg Matrix.det hN
    rw [Matrix.det_mul, h0, mul_zero] at h
    exact w635329.inv.det_pos.ne h
  set s : ℂ := (((Real.sqrt c)⁻¹ : ℝ) : ℂ) with w039754
  have hs0 : s ≠ 0 := by
    rw [w039754]; exact_mod_cast (inv_pos.2 (Real.sqrt_pos.2 hc)).ne'
  have hss : star s * s * (c : ℂ) = 1 := by
    rw [w039754, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
    rw [← mul_inv, Real.mul_self_sqrt hc.le, inv_mul_cancel₀ hc.ne', Complex.ofReal_one]
  refine ⟨fun z i j => (s • (N * (1 + Matrix.of (Y z)))) i j, ?_, ?_, ?_⟩
  · have hU : DifferentiableOn ℂ (fun z i j => (s • (N * (1 + Matrix.of (Y z)))) i j)
        (ball 0 R) := by
      refine differentiableOn_pi.2 fun i => differentiableOn_pi.2 fun j => ?_
      simp only [Matrix.smul_apply, Matrix.mul_apply, Matrix.add_apply, Matrix.of_apply, smul_eq_mul]
      exact (differentiableOn_const _).mul (DifferentiableOn.fun_sum fun l _ =>
        (differentiableOn_const _).mul ((differentiableOn_const _).add (w356727 l j)))
    exact (hU.analyticOnNhd isOpen_ball).mono (closedBall_subset_ball hR)
  · intro z hz
    change (s • (N * (1 + Matrix.of (Y z)))).det ≠ 0
    rw [Matrix.det_smul, Matrix.det_mul]
    exact mul_ne_zero (pow_ne_zero _ hs0) (mul_ne_zero w870936 (w557112 z hz).1)
  · intro z hz
    change (s • (N * (1 + Matrix.of (Y z))))ᴴ * (s • (N * (1 + Matrix.of (Y z)))) = Matrix.of (H z)
    rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Nᴴ, hN, ← w702812 z hz, smul_smul,
      hss, one_smul]

end w439130.w772194.w438592.w813177.w260262
