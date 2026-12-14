module
public import P.M65650

noncomputable section

namespace w439130.w611278

open MeasureTheory Matrix Complex UnitAddTorus MvPolynomial

local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

private lemma v788828.w328908 {g : ℕ} {Y : Matrix (Fin g) (Fin g) ℝ}
    (hY : Y.PosDef) : ∃ c : ℝ, 0 < c ∧ ∀ v : Fin g → ℝ, c * ‖v‖ ^ 2 ≤ v ⬝ᵥ Y *ᵥ v := by
  set S := Metric.sphere (0 : Fin g → ℝ) 1
  have hcont : Continuous fun v : Fin g → ℝ => v ⬝ᵥ Y *ᵥ v := by fun_prop
  have hpos : ∀ v ∈ S, 0 < v ⬝ᵥ Y *ᵥ v := by
    intro v w573381
    have w961853 : v ≠ 0 := by
      rintro rfl
      simp [S] at w573381
    simpa using hY.dotProduct_mulVec_pos w961853
  obtain ⟨B, hB⟩ : BddAbove ((fun v => (v ⬝ᵥ Y *ᵥ v)⁻¹) '' S) :=
    (isCompact_sphere 0 1).bddAbove_image
      (hcont.continuousOn.inv₀ fun v w573381 => (hpos v w573381).ne')
  refine ⟨(max B 1)⁻¹, by positivity, fun v => ?_⟩
  rcases eq_or_ne v 0 with rfl | w573381
  · simp
  have hn : 0 < ‖v‖ := norm_pos_iff.mpr w573381
  set u := ‖v‖⁻¹ • v
  have hu : u ∈ S := by
    simp [S, u, norm_smul, hn.ne']
  have w540136 : v ⬝ᵥ Y *ᵥ v = ‖v‖ ^ 2 * (u ⬝ᵥ Y *ᵥ u) := by
    simp only [u, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
    field_simp
  have hle : (u ⬝ᵥ Y *ᵥ u)⁻¹ ≤ max B 1 := (hB ⟨u, hu, rfl⟩).trans (le_max_left _ _)
  have hpu := hpos u hu
  have : (max B 1)⁻¹ ≤ u ⬝ᵥ Y *ᵥ u := by
    rw [inv_le_comm₀ (by positivity) hpu]
    exact hle
  rw [w540136]
  nlinarith [sq_nonneg ‖v‖]

private lemma w430392 {h : ℤ → ℝ} (h0 : ∀ k, 0 ≤ h k) (hs : Summable h) (g : ℕ) :
    Summable fun n : Fin g → ℤ => ∏ i, h (n i) := by
  induction g with
  | zero => exact Summable.of_finite
  | succ g ih =>
    have w918091 : 0 ≤ h := Pi.le_def.mpr fun k => by simpa using h0 k
    have w860464 : 0 ≤ fun n : Fin g → ℤ => ∏ i, h (n i) :=
      Pi.le_def.mpr fun n => by simpa using Finset.prod_nonneg fun i _ => h0 (n i)
    have hp : Summable fun p : ℤ × (Fin g → ℤ) => h p.1 * ∏ i, h (p.2 i) :=
      Summable.mul_of_nonneg (f := h) (g := fun n : Fin g → ℤ => ∏ i, h (n i)) hs ih w918091 w860464
    refine ((Fin.consEquiv fun _ => ℤ).summable_iff).mp (hp.congr fun p => ?_)
    simp [Fin.consEquiv, Fin.prod_univ_succ]

private lemma w941081 {g : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ)
    (v : Fin g → ℝ) :
    ((fun j => (v j : ℂ)) ⬝ᵥ τ *ᵥ fun j => (v j : ℂ)).im = v ⬝ᵥ (τ.map Complex.im) *ᵥ v := by
  simp [dotProduct, mulVec, Complex.im_sum, Finset.mul_sum]

private lemma w632444 {g : ℕ} (τ : Matrix (Fin g) (Fin g) ℂ) (n : Fin g → ℤ)
    (x : Fin g → ℝ) :
    ‖exp (Real.pi * I * ((fun j => (n j : ℂ)) ⬝ᵥ τ *ᵥ fun j => (n j : ℂ)) +
        2 * Real.pi * I * ((fun j => (n j : ℂ)) ⬝ᵥ fun j => (x j : ℂ)))‖ =
      Real.exp (-Real.pi * ((fun j => (n j : ℝ)) ⬝ᵥ (τ.map Complex.im) *ᵥ fun j => (n j : ℝ))) := by
  rw [Complex.norm_exp]
  congr 1
  have h1 := w941081 τ (fun j => (n j : ℝ))
  have h2 : ((fun j => (n j : ℂ)) ⬝ᵥ fun j => (x j : ℂ)) =
      (((fun j => (n j : ℝ)) ⬝ᵥ x : ℝ) : ℂ) := by
    simp [dotProduct]
  simp only [Complex.ofReal_intCast] at h1
  rw [h2, add_re, mul_re, mul_re, mul_re]
  simp [h1]

private lemma w640123 {g : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : w137641 τ) :
    Summable fun n : Fin g → ℤ =>
      Real.exp (-Real.pi * ((fun j => (n j : ℝ)) ⬝ᵥ (τ.map Complex.im) *ᵥ fun j => (n j : ℝ))) := by
  obtain ⟨c, hc, w144612⟩ := v788828.w328908 hτ.2
  set T : ℝ := c / (g + 1)
  have hT : 0 < T := by positivity
  have h1 : Summable fun k : ℤ => Real.exp (-Real.pi * (T * (k : ℝ) ^ 2)) := by
    simpa using summable_pow_mul_jacobiTheta₂_term_bound 0 hT 0
  refine (w430392 (fun _ => (Real.exp_pos _).le) h1 g).of_nonneg_of_le
    (fun _ => (Real.exp_pos _).le) fun n => ?_
  rw [← Real.exp_sum, Real.exp_le_exp]
  set v : Fin g → ℝ := fun j => (n j : ℝ)
  have hsum : ∑ i, v i ^ 2 ≤ (g + 1) * ‖v‖ ^ 2 := by
    calc ∑ i, v i ^ 2 ≤ ∑ _i : Fin g, ‖v‖ ^ 2 := Finset.sum_le_sum fun i _ => by
          have := norm_le_pi_norm v i
          rw [Real.norm_eq_abs] at this
          nlinarith [abs_nonneg (v i), sq_abs (v i)]
      _ = g * ‖v‖ ^ 2 := by simp
      _ ≤ (g + 1) * ‖v‖ ^ 2 := by nlinarith [sq_nonneg ‖v‖]
  have := w144612 v
  have hTs : T * ∑ i, v i ^ 2 ≤ c * ‖v‖ ^ 2 := by
    calc T * ∑ i, v i ^ 2 ≤ T * ((g + 1) * ‖v‖ ^ 2) := by gcongr
      _ = c * ‖v‖ ^ 2 := by simp only [T]; field_simp
  have hpi := Real.pi_pos
  have w573381 : ∑ i, -Real.pi * (T * (n i : ℝ) ^ 2) = -Real.pi * (T * ∑ i, v i ^ 2) := by
    simp [v, Finset.mul_sum]
  rw [w573381]
  nlinarith

private lemma w562248 {g : ℕ} (n : Fin g → ℤ) :
    ∫ t, mFourier n t = if n = 0 then 1 else 0 := by
  have h := (orthonormal_iff_ite.mp (orthonormal_mFourier (d := Fin g))) 0 n
  rw [ContinuousMap.inner_toLp] at h
  simpa [mFourier_zero, eq_comm] using h

private lemma w237129 {g M : ℕ} (hM : 0 < M) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : w137641 τ) : ∃ x : Fin g → ℝ,
      w304546 M τ (fun j => (x j : ℂ)) ((fun _ => ⟨0, hM⟩, fun _ => ⟨0, hM⟩) :
        w935068 g M) ≠ 0 := by
  by_contra! hx
  set q : (Fin g → ℤ) → ℂ := fun n =>
    exp (Real.pi * I * ((fun j => (n j : ℂ)) ⬝ᵥ τ *ᵥ fun j => (n j : ℂ)))
  set F : (Fin g → ℤ) → UnitAddTorus (Fin g) → ℂ := fun n t => q n * mFourier n t
  have hq : ∀ n, ‖q n‖ =
      Real.exp (-Real.pi * ((fun j => (n j : ℝ)) ⬝ᵥ (τ.map Complex.im) *ᵥ fun j => (n j : ℝ))) := by
    intro n
    simpa [q] using w632444 τ n 0
  have hF_int : ∀ n, Integrable (F n) := fun n =>
    ((mFourier n).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)).const_mul (q n)
  have hF_le : ∀ n t, ‖F n t‖ ≤ ‖q n‖ := fun n t => by
    rw [norm_mul]
    calc ‖q n‖ * ‖mFourier n t‖ ≤ ‖q n‖ * ‖mFourier n‖ := by
          gcongr; exact (mFourier n).norm_coe_le_norm t
      _ = ‖q n‖ := by rw [mFourier_norm, mul_one]
  have hF_sum : Summable fun n => ∫ t, ‖F n t‖ := by
    refine (w640123 hτ).of_nonneg_of_le (fun n => integral_nonneg fun _ =>
      norm_nonneg _) fun n => ?_
    rw [← hq n]
    calc ∫ t, ‖F n t‖ ≤ ∫ _t : UnitAddTorus (Fin g), ‖q n‖ :=
          integral_mono (hF_int n).norm (integrable_const _) (hF_le n)
      _ = ‖q n‖ := by simp
  have w313712 : ∫ t, ∑' n, F n t = 1 := by
    rw [← integral_tsum_of_summable_integral_norm hF_int hF_sum, tsum_eq_single 0]
    · simp [F, q, w562248]
    · intro n hn
      simp [F, integral_const_mul, w562248, hn]
  have w688553 : ∀ x : Fin g → ℝ, ∑' n, F n (fun i => (x i : UnitAddCircle)) = 0 := by
    intro x
    rw [← hx x, w304546]
    refine tsum_congr fun n => ?_
    simp only [F, q, mFourier, ContinuousMap.coe_mk, fourier_coe_apply]
    rw [← Complex.exp_sum, ← Complex.exp_add]
    congr 1
    simp [dotProduct, Finset.mul_sum]
    ring_nf
  have w579418 : ∫ t, ∑' n, F n t = 0 := by
    rw [integral_preimage _ 0]
    simp [w688553]
  exact one_ne_zero (w313712.symm.trans w579418)

public theorem w831660 : w122312 := by
  intro g M hM L _ i τ hτ hX
  rw [w798904, RingHom.mem_ker, MvPolynomial.eval₂Hom_X'] at hX
  obtain ⟨x, hx⟩ := w237129 hM hτ
  exact hx (congrFun hX _)

end w439130.w611278
