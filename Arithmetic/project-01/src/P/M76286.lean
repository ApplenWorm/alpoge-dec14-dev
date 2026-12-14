import Mathlib
import P.M64212
set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra

namespace w810138.w468798

private lemma w344981 {n : Type} [Fintype n] [DecidableEq n] (X Y b : Matrix n n ℂ)
    (hX : X.det ≠ 0) (hY : Y.det ≠ 0) :
    X * Y.adjugate * b * Y * X.adjugate - (X.det * Y.det) • b =
      (X.det * Y.det) • (X * Y⁻¹ * b * (Y * X⁻¹) - b) := by
  have w093696 : X.adjugate = X.det • X⁻¹ := by
    rw [Matrix.inv_def, smul_smul, Ring.inverse_eq_inv, mul_inv_cancel₀ hX, one_smul]
  have w817816 : Y.adjugate = Y.det • Y⁻¹ := by
    rw [Matrix.inv_def, smul_smul, Ring.inverse_eq_inv, mul_inv_cancel₀ hY, one_smul]
  rw [w093696, w817816, smul_sub]
  simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, Matrix.mul_assoc]

private lemma w651956 {n : Type} [Fintype n] [DecidableEq n] (k : ℂ) (hk : k ≠ 0)
    (P Q b : Matrix n n ℂ) (hPQ : P * Q = 1) :
    (k • P) * b * (k • P)⁻¹ = P * b * Q := by
  have hinv : (k • P)⁻¹ = k⁻¹ • Q := Matrix.inv_eq_right_inv (by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hk, one_smul, hPQ])
  rw [hinv]
  simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul]
  rw [inv_mul_cancel₀ hk, one_smul]

private lemma w131229 {n : Type} [Fintype n] [DecidableEq n]
    (ℓ : Matrix n n ℂ →ₗ[ℂ] ℂ) (M : Matrix n n ℂ) :
    ℓ M = ∑ i, ∑ j, M i j * ℓ (Matrix.single i j 1) := by
  conv_lhs => rw [Matrix.matrix_eq_sum_single M]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [show Matrix.single i j (M i j) = M i j • Matrix.single i j (1 : ℂ) by
    rw [Matrix.smul_single, smul_eq_mul, mul_one], map_smul, smul_eq_mul]

private lemma w386495 {g : ℕ} (γ : w467740 g) : w154094 ℂ γ * w154094 ℂ γ⁻¹ = 1 := by
  have h1 : (γ : v460876 g ℤ) * ((γ⁻¹ : w467740 g) : v460876 g ℤ) = 1 := congrArg Subtype.val (mul_inv_cancel γ)
  simp only [w154094]
  rw [show (Int.cast : ℤ → ℂ) = ⇑(Int.castRingHom ℂ) from rfl, ← Matrix.map_mul, h1,
    Matrix.map_one _ (map_zero _) (map_one _)]

theorem w419587 : w737235 := by
  unfold w737235 v999912 w337852
  intro w721042 w813406 g m d _ _ U v1 C h S Γ 𝔥 s w656176 w579066 hcov hpre hΓ w976298 hs hgm h0 w000881 γ hγ V b hV hb
  rw [← Submodule.Quotient.mk_eq_zero, ← Module.forall_dual_apply_eq_zero_iff ℂ]
  intro φ
  let ℓ : v460876 g ℂ →ₗ[ℂ] ℂ := φ.comp V.mkQ
  have hℓ : ∀ x ∈ V, ℓ x = 0 := fun x hx => by
    simp [ℓ, (Submodule.Quotient.mk_eq_zero V).mpr hx]
  change ℓ (w919917 ℂ γ b - b) = 0
  let w213904 : w052118 g d (w768082 g × w768082 g) → v460876 g ℂ := fun p => Matrix.of fun i j => p.2.2 (i, j)
  let w892880 : w052118 g d (w768082 g × w768082 g) → v460876 g ℂ := fun p =>
    w213904 p * (C.w517287 p.2.1).adjugate * b * C.w517287 p.2.1 * (w213904 p).adjugate -
      ((w213904 p).det * (C.w517287 p.2.1).det) • b
  let F : w052118 g d (w768082 g × w768082 g) → ℂ := fun p => ℓ (w892880 p)
  have w104645 : ∀ p ∈ S, AnalyticAt ℝ F p := by
    intro p hp
    refine AnalyticAt.restrictScalars (𝕜' := ℂ) ?_
    obtain ⟨hmul, -, w557112⟩ := w721042 ℂ (w052118 g d (w768082 g × w768082 g)) {p}
    have hE : w906474 ℂ w213904 {p} := fun i j q _ => by
      exact ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : w768082 g × w768082 g => ℂ) (i, j)).comp
        ((ContinuousLinearMap.snd ℂ _ _).comp (ContinuousLinearMap.snd ℂ _ _))).analyticAt q
    have hG : w906474 ℂ (fun q : w052118 g d (w768082 g × w768082 g) => C.w517287 q.2.1) {p} := by
      intro i j q hq
      rw [Set.mem_singleton_iff] at hq
      subst hq
      have hpr : AnalyticAt ℂ (fun r : w052118 g d (w768082 g × w768082 g) => r.2.1) q :=
        ((ContinuousLinearMap.fst ℂ (w541248 g) (w768082 g × w768082 g → ℂ)).comp
          (ContinuousLinearMap.snd ℂ (d → ℂ) (v996760 g (w768082 g × w768082 g)))).analyticAt q
      exact AnalyticAt.comp (x := q) (f := fun r : w052118 g d (w768082 g × w768082 g) => r.2.1)
        (C.w681595 i j q.2.1 (w976298 q hp)) hpr
    have hbc : w906474 ℂ (fun _ : w052118 g d (w768082 g × w768082 g) => b) {p} := fun i j q _ => analyticAt_const
    obtain ⟨w863748, w983016, -⟩ := w557112 _ w213904 hE
    obtain ⟨w925793, w764993, -⟩ := w557112 _ _ hG
    have h4 := (hmul _ _ _ _ _ (hmul _ _ _ _ _ (hmul _ _ _ _ _ (hmul _ _ _ _ _ hE w764993).1 hbc).1
      hG).1 w983016).1
    have hM : ∀ i j, AnalyticAt ℂ (fun q => w892880 q i j) p := fun i j => by
      simp only [w892880, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      exact (h4 i j p rfl).sub (((w863748 p rfl).mul (w925793 p rfl)).mul analyticAt_const)
    have hF : F = fun q => ∑ i, ∑ j, w892880 q i j * ℓ (Matrix.single i j 1) :=
      funext fun q => w131229 ℓ (w892880 q)
    rw [hF]
    exact Finset.analyticAt_fun_sum _ fun i _ => Finset.analyticAt_fun_sum _ fun j _ =>
      (hM i j).mul analyticAt_const
  let σ : (d → ℂ) → v996760 g (w768082 g × w768082 g) := fun w => (s w, fun e => w656176 w e.1 e.2)
  have hσ : ContinuousAt σ w579066 :=
    hs.prodMk (continuousAt_pi.2 fun e => (hgm e.1 e.2 w579066 rfl).continuousAt)
  have w715842 : ∀ w, w213904 (w, σ w) = w656176 w := fun w => by ext i j; rfl
  have w114966 : ∀ᶠ w in 𝓝 w579066, (w, σ w) ∈ S ∧ F (w, σ w) = 0 := by
    filter_upwards [w000881] with w ⟨w945463, w293587, hc⟩
    refine ⟨w945463, ?_⟩
    obtain ⟨hμ, hY⟩ := C.ne (s w) w293587
    have w633315 := hc.1
    have hX : (w656176 w).det ≠ 0 := by
      rw [Matrix.det_mul] at w633315
      exact left_ne_zero_of_mul w633315
    have w388665 : IsUnit (C.w517287 (s w)).det := isUnit_iff_ne_zero.mpr hY
    have w815779 : IsUnit (w656176 w).det := isUnit_iff_ne_zero.mpr hX
    have w073541 : (C.G (s w))⁻¹ = C.μ (s w) • (C.w517287 (s w))⁻¹ := Matrix.inv_eq_right_inv (by
      rw [w591428.G, Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hμ, one_smul,
        Matrix.mul_nonsing_inv _ w388665])
    have hconj : w656176 w * (C.G (s w))⁻¹ * b * (w656176 w * (C.G (s w))⁻¹)⁻¹ =
        w656176 w * (C.w517287 (s w))⁻¹ * b * (C.w517287 (s w) * (w656176 w)⁻¹) := by
      rw [w073541, Matrix.mul_smul]
      refine w651956 _ hμ _ _ b ?_
      rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul_cancel_left _ _ w388665, Matrix.mul_nonsing_inv _ w815779]
    have hmem := hc.2 V b hV hb
    dsimp only at hmem
    rw [hconj] at hmem
    simp only [F, w892880, w715842]
    rw [w344981 _ _ _ hX hY, map_smul, hℓ _ hmem, smul_zero]
  have w579418 := w813406 g d (w768082 g × w768082 g) h S Γ hcov hpre F w104645 ⟨w579066, σ, hσ, w114966⟩
  obtain ⟨hp0, w547309, hc0⟩ := w000881.self_of_nhds
  have w183926 : γ⁻¹ ∈ Γ := Γ.inv_mem hγ
  have hq := hcov.w050415 γ⁻¹ w183926 (w579066, σ w579066) hp0
  have w205586 := w579418 _ hq
  obtain ⟨κ, hκ, w112793⟩ := C.w163620 γ⁻¹ (hΓ w183926) (s w579066) (w976298 _ hp0)
  obtain ⟨hμ0, hA⟩ := C.ne (s w579066) w547309
  set A := C.w517287 (s w579066) with w948971
  have w020695 : IsUnit A.det := isUnit_iff_ne_zero.mpr hA
  have hPi : w154094 ℂ γ⁻¹ * w154094 ℂ γ = 1 := by
    simpa using w386495 γ⁻¹
  have hX : (w656176 w579066).det ≠ 0 := by
    have := hc0.1
    rw [Matrix.det_mul] at this
    exact left_ne_zero_of_mul this
  have w232390 : (w154094 ℂ γ⁻¹).det ≠ 0 := by
    intro w918091
    have := congrArg Matrix.det hPi
    rw [Matrix.det_mul, w918091, zero_mul, Matrix.det_one] at this
    exact zero_ne_one this
  have hY : (κ • (w154094 ℂ γ⁻¹ * A)).det ≠ 0 := by
    rw [Matrix.det_smul, Matrix.det_mul]
    exact mul_ne_zero (pow_ne_zero _ hκ) (mul_ne_zero w232390 hA)
  have hXe : w656176 w579066 = (C.μ (s w579066))⁻¹ • A := h0
  have w235128 : (w656176 w579066)⁻¹ = C.μ (s w579066) • A⁻¹ := Matrix.inv_eq_right_inv (by
    rw [hXe, Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hμ0, one_smul,
      Matrix.mul_nonsing_inv _ w020695])
  have w740560 : (κ • (w154094 ℂ γ⁻¹ * A))⁻¹ = κ⁻¹ • (A⁻¹ * w154094 ℂ γ) := Matrix.inv_eq_right_inv (by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hκ, one_smul,
      Matrix.mul_assoc, Matrix.mul_nonsing_inv_cancel_left _ _ w020695, hPi])
  have hXY : w656176 w579066 * (κ • (w154094 ℂ γ⁻¹ * A))⁻¹ = ((C.μ (s w579066))⁻¹ * κ⁻¹) • w154094 ℂ γ := by
    rw [w740560, hXe, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      Matrix.mul_nonsing_inv_cancel_left _ _ w020695]
  have hYX : κ • (w154094 ℂ γ⁻¹ * A) * (w656176 w579066)⁻¹ = (κ * C.μ (s w579066)) • w154094 ℂ γ⁻¹ := by
    rw [w235128, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      Matrix.mul_nonsing_inv_cancel_right _ _ w020695]
  simp only [F, w892880, w468274] at w205586
  rw [show w213904 (w579066, w177209 γ⁻¹ (σ w579066).1, (σ w579066).2) = w656176 w579066 from by ext i j; rfl,
    show (σ w579066).1 = s w579066 from rfl, w112793, w344981 _ _ _ hX hY, hXY, hYX, map_smul,
    smul_eq_mul] at w205586
  have hconj : ((C.μ (s w579066))⁻¹ * κ⁻¹) • w154094 ℂ γ * b * ((κ * C.μ (s w579066)) • w154094 ℂ γ⁻¹) =
      w919917 ℂ γ b := by
    simp only [w919917, Matrix.mul_smul, Matrix.smul_mul, smul_smul]
    rw [show κ * C.μ (s w579066) * ((C.μ (s w579066))⁻¹ * κ⁻¹) = 1 by field_simp, one_smul]
  rw [hconj] at w205586
  exact (mul_eq_zero.mp w205586).resolve_left (mul_ne_zero hX hY)

end w810138.w468798
