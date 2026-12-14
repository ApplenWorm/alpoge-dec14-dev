import Mathlib

set_option autoImplicit false
noncomputable section
open Filter Topology Metric Set

namespace w228282.w854523

local notation:70 A:70 " ⬝ₘ " B:71 => @HMul.hMul _ _ _ Matrix.instHMulOfFintypeOfMulOfAddCommMonoid A B

variable {G : ℕ}

def w282760 (w196953 : Matrix (Fin G ⊕ Fin G) (Fin G ⊕ Fin G) ℂ) (Δ : Matrix (Fin G) (Fin G) ℂ) : Matrix (Fin G) (Fin G) ℂ :=
  (w196953⁻¹ ⬝ₘ Matrix.fromRows Δ 0).toRows₂

theorem w212300 (w196953 : Matrix (Fin G ⊕ Fin G) (Fin G ⊕ Fin G) ℂ) (w617340 : w196953.det ≠ 0) (T₀ : Matrix (Fin G) (Fin G) ℂ)
    (hcol : ∀ a j, w196953 a (Sum.inl j) = Matrix.fromRows T₀ 1 a j) (Δ : Matrix (Fin G) (Fin G) ℂ)
    (h : w282760 w196953 Δ = 0) : Δ = 0 := by
  have w255361 : IsUnit w196953.det := isUnit_iff_ne_zero.2 w617340
  set Y := w196953⁻¹ ⬝ₘ Matrix.fromRows Δ 0 with hY
  have w594193 : Y = Matrix.fromRows Y.toRows₁ 0 := by
    rw [← h, w282760, ← hY, Matrix.fromRows_toRows]
  have e : Matrix.fromRows Δ 0 = w196953 ⬝ₘ Y := by
    rw [hY, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ w255361, Matrix.one_mul]
  rw [w594193] at e
  have e2 : w196953 ⬝ₘ Matrix.fromRows Y.toRows₁ (0 : Matrix (Fin G) (Fin G) ℂ) = Matrix.fromRows T₀ 1 ⬝ₘ Y.toRows₁ := by
    ext a j
    simp only [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.fromRows_apply_inl, Matrix.fromRows_apply_inr,
      Matrix.zero_apply, mul_zero, Finset.sum_const_zero, add_zero, hcol]
  rw [e2] at e
  have w694113 := congrArg Matrix.toRows₂ e
  simp only [Matrix.toRows₂_fromRows, Matrix.fromRows_mul, Matrix.one_mul] at w694113
  have w033666 := congrArg Matrix.toRows₁ e
  simp only [Matrix.toRows₁_fromRows, Matrix.fromRows_mul] at w033666
  rw [← w694113, Matrix.mul_zero] at w033666
  exact w033666

def Ab (w196953 : Matrix (Fin G ⊕ Fin G) (Fin G ⊕ Fin G) ℂ) (T : Matrix (Fin G) (Fin G) ℂ) : Matrix (Fin G) (Fin G) ℂ :=
  (w196953⁻¹ ⬝ₘ Matrix.fromRows T 1).toRows₁
def w808137 (w196953 : Matrix (Fin G ⊕ Fin G) (Fin G ⊕ Fin G) ℂ) (T : Matrix (Fin G) (Fin G) ℂ) : Matrix (Fin G) (Fin G) ℂ :=
  (w196953⁻¹ ⬝ₘ Matrix.fromRows T 1).toRows₂

theorem v233583 (w196953 : Matrix (Fin G ⊕ Fin G) (Fin G ⊕ Fin G) ℂ) (w617340 : w196953.det ≠ 0) (A k M : Matrix (Fin G) (Fin G) ℂ)
    (e : Matrix.fromRows A 1 ⬝ₘ k = w196953 ⬝ₘ Matrix.fromRows 1 M) : Ab w196953 A * k = 1 ∧ w808137 w196953 A * k = M := by
  have w255361 : IsUnit w196953.det := isUnit_iff_ne_zero.2 w617340
  have e2 : (w196953⁻¹ ⬝ₘ Matrix.fromRows A 1) ⬝ₘ k = Matrix.fromRows 1 M := by
    rw [Matrix.mul_assoc, e, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ w255361, Matrix.one_mul]
  rw [← Matrix.fromRows_toRows (w196953⁻¹ ⬝ₘ Matrix.fromRows A 1), Matrix.fromRows_mul] at e2
  exact ⟨by simpa [Ab] using congrArg Matrix.toRows₁ e2, by simpa [w808137] using congrArg Matrix.toRows₂ e2⟩

theorem w865285 (w196953 : Matrix (Fin G ⊕ Fin G) (Fin G ⊕ Fin G) ℂ) (T Δ : Matrix (Fin G) (Fin G) ℂ) (t : ℂ) :
    w808137 w196953 (T + t • Δ) = w808137 w196953 T + t • w282760 w196953 Δ := by
  have e : Matrix.fromRows (T + t • Δ) (1 : Matrix (Fin G) (Fin G) ℂ) =
      Matrix.fromRows T 1 + t • Matrix.fromRows Δ 0 := by
    ext a j
    rcases a with a | a <;> simp
  simp only [w808137, w282760, e, Matrix.mul_add, Matrix.mul_smul]
  ext i j
  simp

theorem w737490 (w196953 : Matrix (Fin G ⊕ Fin G) (Fin G ⊕ Fin G) ℂ) (T Δ : Matrix (Fin G) (Fin G) ℂ) (t : ℂ) :
    Ab w196953 (T + t • Δ) = Ab w196953 T + t • (w196953⁻¹ ⬝ₘ Matrix.fromRows Δ 0).toRows₁ := by
  have e : Matrix.fromRows (T + t • Δ) (1 : Matrix (Fin G) (Fin G) ℂ) =
      Matrix.fromRows T 1 + t • Matrix.fromRows Δ 0 := by
    ext a j
    rcases a with a | a <;> simp
  simp only [Ab, e, Matrix.mul_add, Matrix.mul_smul]
  ext i j
  simp

theorem w062042 {h : ℂ → ℂ} (hc : ContinuousAt h 0) : HasDerivAt (fun t => t * h t) (h 0) 0 := by
  rw [hasDerivAt_iff_tendsto_slope]
  have e : ∀ t ∈ ({0}ᶜ : Set ℂ), slope (fun t => t * h t) 0 t = h t := by
    intro t ht
    rw [slope_def_field]
    simp only [zero_mul, sub_zero]
    field_simp [show t ≠ 0 from ht]
  exact (tendsto_nhdsWithin_of_tendsto_nhds hc).congr' (eventually_nhdsWithin_of_forall fun t ht => (e t ht).symm)

open MvPolynomial in
def w539019 (w196953 : Matrix (Fin G ⊕ Fin G) (Fin G ⊕ Fin G) ℂ) :
    Matrix (Fin G ⊕ Fin G) (Fin G) (MvPolynomial (Fin G × Fin G) ℂ) :=
  (w196953⁻¹.map C) ⬝ₘ Matrix.fromRows (Matrix.of fun i j => (X (i, j) : MvPolynomial (Fin G × Fin G) ℂ)) 1

def w061024 (w196953 : Matrix (Fin G ⊕ Fin G) (Fin G ⊕ Fin G) ℂ) : Matrix (Fin G) (Fin G) (MvPolynomial (Fin G × Fin G) ℂ) :=
  (w539019 w196953).toRows₂ * ((w539019 w196953).toRows₁).adjugate

def w801414 (T : Matrix (Fin G) (Fin G) ℂ) : MvPolynomial (Fin G × Fin G) ℂ →+* ℂ := MvPolynomial.eval fun p => T p.1 p.2

theorem w508633 (w196953 : Matrix (Fin G ⊕ Fin G) (Fin G ⊕ Fin G) ℂ) (T : Matrix (Fin G) (Fin G) ℂ) :
    (w539019 w196953).map (w801414 T) = w196953⁻¹ ⬝ₘ Matrix.fromRows T 1 := by
  ext a j
  simp only [w539019, Matrix.map_apply, Matrix.mul_apply]
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_mul]
  rcases k with k | k <;> simp [w801414, Matrix.one_apply, apply_ite]
  all_goals (split_ifs <;> simp_all)

theorem w914090 (w196953 : Matrix (Fin G ⊕ Fin G) (Fin G ⊕ Fin G) ℂ) (T : Matrix (Fin G) (Fin G) ℂ) :
    (w061024 w196953).map (w801414 T) = w808137 w196953 T * (Ab w196953 T).adjugate := by
  have h1 : ((w539019 w196953).toRows₁).map (w801414 T) = Ab w196953 T := by
    rw [Ab, ← w508633]; rfl
  have h2 : ((w539019 w196953).toRows₂).map (w801414 T) = w808137 w196953 T := by
    rw [w808137, ← w508633]; rfl
  rw [w061024, Matrix.map_mul, ← h1, ← h2]
  congr 1
  exact (RingHom.map_adjugate (w801414 T) _)

theorem w327000 (φ : Matrix (Fin G) (Fin G) ℂ →ₗ[ℂ] ℂ) (M : Matrix (Fin G) (Fin G) ℂ) :
    φ M = ∑ i, ∑ j, M i j * φ (Matrix.single i j 1) := by
  conv_lhs => rw [Matrix.matrix_eq_sum_single M]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [← smul_eq_mul, ← map_smul, Matrix.smul_single, smul_eq_mul, mul_one]

def v921748 (w196953 : Matrix (Fin G ⊕ Fin G) (Fin G ⊕ Fin G) ℂ) (φ : Matrix (Fin G) (Fin G) ℂ →ₗ[ℂ] ℂ) :
    MvPolynomial (Fin G × Fin G) ℂ :=
  ∑ i, ∑ j, w061024 w196953 i j * MvPolynomial.C (φ (Matrix.single i j 1))

theorem w268161 (w196953 : Matrix (Fin G ⊕ Fin G) (Fin G ⊕ Fin G) ℂ) (φ : Matrix (Fin G) (Fin G) ℂ →ₗ[ℂ] ℂ)
    (T : Matrix (Fin G) (Fin G) ℂ) : w801414 T (v921748 w196953 φ) = φ (w808137 w196953 T * (Ab w196953 T).adjugate) := by
  rw [w327000 φ, ← w914090]
  simp only [v921748, map_sum, map_mul, Matrix.map_apply]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp [w801414]

theorem w917389 (w196953 : Matrix (Fin G ⊕ Fin G) (Fin G ⊕ Fin G) ℂ) (Δ Δ' : Matrix (Fin G) (Fin G) ℂ) :
    w282760 w196953 (Δ - Δ') = w282760 w196953 Δ - w282760 w196953 Δ' := by
  have e : Matrix.fromRows (Δ - Δ') (0 : Matrix (Fin G) (Fin G) ℂ) = Matrix.fromRows Δ 0 - Matrix.fromRows Δ' 0 := by
    ext a j
    rcases a with a | a <;> simp
  simp only [w282760, e, Matrix.mul_sub]
  ext i j
  simp

theorem w293389 (w196953 : Matrix (Fin G ⊕ Fin G) (Fin G ⊕ Fin G) ℂ) (X : Matrix (Fin G) (Fin G) ℂ) (i j : Fin G) :
    w282760 w196953 X i j = ∑ k, w196953⁻¹ (Sum.inr i) (Sum.inl k) * X k j := by
  simp [w282760, Matrix.mul_apply, Fintype.sum_sum_type]

theorem w550926 {A k : Matrix (Fin G) (Fin G) ℂ} (h : A * k = 1) : k * A = 1 := by
  have hu : IsUnit A.det := by
    have := congrArg Matrix.det h
    rw [Matrix.det_mul, Matrix.det_one] at this
    exact isUnit_iff_ne_zero.2 (left_ne_zero_of_mul_eq_one this)
  rw [← Matrix.inv_eq_right_inv h]
  exact Matrix.nonsing_inv_mul _ hu

theorem w125496 (w196953 : Matrix (Fin G ⊕ Fin G) (Fin G ⊕ Fin G) ℂ) : Continuous fun X : Matrix (Fin G) (Fin G) ℂ => Ab w196953 X := by
  refine continuous_pi fun a => continuous_pi fun b => ?_
  simp only [Ab, Matrix.toRows₁, Matrix.of_apply, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.fromRows_apply_inl,
    Matrix.fromRows_apply_inr]
  fun_prop

theorem w302937 {m : ℕ} (w196953 : Matrix (Fin G ⊕ Fin G) (Fin G ⊕ Fin G) ℂ) (w617340 : w196953.det ≠ 0)
    (T₀ : Matrix (Fin G) (Fin G) ℂ) (hcol : ∀ a j, w196953 a (Sum.inl j) = Matrix.fromRows T₀ 1 a j)
    {D' : Set (Fin m → ℂ)} (hD' : IsOpen D') (h0 : (0 : Fin m → ℂ) ∈ D')
    (Φ : (Fin m → ℂ) → Matrix (Fin G) (Fin G) ℂ) (Ξ : Fin m → Matrix (Fin G) (Fin G) ℂ)
    (w943557 : LinearIndependent ℂ Ξ) (han : ∀ i j, AnalyticOnNhd ℂ (fun w => Φ w i j) D') (w120671 : Φ 0 = T₀)
    (w775088 : ∀ c ∈ D', ∃ k : Matrix (Fin G) (Fin G) ℂ, k.det ≠ 0 ∧
      Matrix.fromRows (Φ c) 1 ⬝ₘ k = w196953 ⬝ₘ Matrix.fromRows 1 (∑ i, c i • Ξ i))
    (V : Set (Matrix (Fin G) (Fin G) ℂ))
    (hV : ∀ Δ, Δ ∈ V ↔ ∃ y, Δ = Matrix.of (fderiv ℂ (fun w i j => Φ w i j) 0 y)) :
    ∃ 𝒬 : Set (MvPolynomial (Fin G × Fin G) ℂ),
      (∀ P ∈ 𝒬, ∀ T ∈ Φ '' D', MvPolynomial.eval (fun p => T p.1 p.2) P = 0) ∧
      ∀ Δ, (∀ P ∈ 𝒬, deriv (fun t : ℂ => MvPolynomial.eval (fun p => (T₀ + t • Δ) p.1 p.2) P) 0 = 0) → Δ ∈ V := by
  classical
  refine ⟨{P | ∃ φ : Matrix (Fin G) (Fin G) ℂ →ₗ[ℂ] ℂ, (∀ i, φ (Ξ i) = 0) ∧ P = v921748 w196953 φ}, ?_, ?_⟩
  · rintro P ⟨φ, hφ, rfl⟩ T ⟨c, hc, rfl⟩
    change w801414 (Φ c) (v921748 w196953 φ) = 0
    rw [w268161]
    obtain ⟨k, -, hk⟩ := w775088 c hc
    obtain ⟨h1, h2⟩ := v233583 w196953 w617340 (Φ c) k _ hk
    have h3 : k * Ab w196953 (Φ c) = 1 := w550926 h1
    have e : w808137 w196953 (Φ c) * (Ab w196953 (Φ c)).adjugate = (Ab w196953 (Φ c)).det • ∑ i, c i • Ξ i := by
      calc w808137 w196953 (Φ c) * (Ab w196953 (Φ c)).adjugate
          = w808137 w196953 (Φ c) * (k * Ab w196953 (Φ c)) * (Ab w196953 (Φ c)).adjugate := by rw [h3, Matrix.mul_one]
        _ = (w808137 w196953 (Φ c) * k) * (Ab w196953 (Φ c) * (Ab w196953 (Φ c)).adjugate) := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [h2, Matrix.mul_adjugate, Matrix.mul_smul, Matrix.mul_one]
    rw [e, map_smul, map_sum]
    simp [hφ]
  · intro Δ hΔ
    obtain ⟨w450000, -, w532320⟩ := w775088 0 h0
    rw [w120671] at w532320
    obtain ⟨w671926, hB0⟩ := v233583 w196953 w617340 T₀ w450000 _ w532320
    simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero] at hB0
    have w360759 : w450000 * Ab w196953 T₀ = 1 := w550926 w671926
    have w632791 : w808137 w196953 T₀ = 0 := by
      calc w808137 w196953 T₀ = w808137 w196953 T₀ * (w450000 * Ab w196953 T₀) := by rw [w360759, Matrix.mul_one]
        _ = (w808137 w196953 T₀ * w450000) * Ab w196953 T₀ := by rw [Matrix.mul_assoc]
        _ = 0 := by rw [hB0, Matrix.zero_mul]
    have w057948 : (Ab w196953 T₀).det ≠ 0 := by
      have := congrArg Matrix.det w671926
      rw [Matrix.det_mul, Matrix.det_one] at this
      exact left_ne_zero_of_mul_eq_one this
    have w195751 : ∀ X : Matrix (Fin G) (Fin G) ℂ, Continuous fun t : ℂ => Ab w196953 (T₀ + t • X) := by
      intro X
      simp only [w737490]
      exact continuous_const.add (continuous_id.smul continuous_const)
    have w197245 : ∀ φ : Matrix (Fin G) (Fin G) ℂ →ₗ[ℂ] ℂ,
        deriv (fun t : ℂ => w801414 (T₀ + t • Δ) (v921748 w196953 φ)) 0 = φ (w282760 w196953 Δ * (Ab w196953 T₀).adjugate) := by
      intro φ
      have e : ∀ t : ℂ, w801414 (T₀ + t • Δ) (v921748 w196953 φ) = t * φ (w282760 w196953 Δ * (Ab w196953 (T₀ + t • Δ)).adjugate) := by
        intro t
        rw [w268161, w865285, w632791, zero_add, Matrix.smul_mul, map_smul, smul_eq_mul]
      simp only [e]
      have hc : ContinuousAt (fun t : ℂ => φ (w282760 w196953 Δ * (Ab w196953 (T₀ + t • Δ)).adjugate)) 0 :=
        ((LinearMap.continuous_of_finiteDimensional φ).comp
          (continuous_const.matrix_mul (w195751 Δ).matrix_adjugate)).continuousAt
      have k := w062042 hc
      simp only [zero_smul, add_zero] at k
      exact k.deriv
    have htan : ∀ y : Fin m → ℂ, w282760 w196953 (Matrix.of (fderiv ℂ (fun w i j => Φ w i j) 0 y)) =
        (∑ i, y i • Ξ i) * Ab w196953 T₀ := by
      intro y
      have hdiff : DifferentiableAt ℂ (fun w i j => Φ w i j) 0 :=
        differentiableAt_pi.2 fun i => differentiableAt_pi.2 fun j => (han i j 0 h0).differentiableAt
      have w706694 : HasDerivAt (fun s : ℂ => fun i j => Φ (s • y) i j) (fderiv ℂ (fun w i j => Φ w i j) 0 y) 0 := by
        have w456038 : HasDerivAt (fun s : ℂ => s • y) ((1 : ℂ) • y) 0 := (hasDerivAt_id (0 : ℂ)).smul_const y
        rw [one_smul] at w456038
        have w475049 : HasFDerivAt (fun w i j => Φ w i j) (fderiv ℂ (fun w i j => Φ w i j) 0) ((0 : ℂ) • y) := by
          rw [zero_smul]
          exact hdiff.hasFDerivAt
        exact w475049.comp_hasDerivAt (0 : ℂ) w456038
      have w000881 : ∀ᶠ s in 𝓝 (0 : ℂ), s • y ∈ D' := by
        have : Continuous fun s : ℂ => s • y := continuous_id.smul continuous_const
        exact this.continuousAt.preimage_mem_nhds (by rw [zero_smul]; exact hD'.mem_nhds h0)
      ext i j
      have hL : HasDerivAt (fun s : ℂ => ∑ k, w196953⁻¹ (Sum.inr i) (Sum.inl k) * (Φ (s • y) k j - T₀ k j))
          (w282760 w196953 (Matrix.of (fderiv ℂ (fun w i j => Φ w i j) 0 y)) i j) 0 := by
        rw [w293389]
        refine HasDerivAt.fun_sum fun k _ => ?_
        have := ((hasDerivAt_pi.1 ((hasDerivAt_pi.1 w706694) k)) j).sub_const (T₀ k j)
        simpa using this.const_mul (w196953⁻¹ (Sum.inr i) (Sum.inl k))
      have w797648 : ContinuousAt (fun s : ℂ => ((∑ i, y i • Ξ i) * Ab w196953 (Φ (s • y))) i j) 0 := by
        have w140745 : ContinuousAt (fun s : ℂ => Φ (s • y)) 0 :=
          continuousAt_pi.2 fun a => continuousAt_pi.2 fun b =>
            ((hasDerivAt_pi.1 ((hasDerivAt_pi.1 w706694) a)) b).continuousAt
        have h1 : ContinuousAt (fun s : ℂ => Ab w196953 (Φ (s • y))) 0 :=
          (w125496 w196953).continuousAt.comp (f := fun s : ℂ => Φ (s • y)) w140745
        have h2 : Continuous fun M : Matrix (Fin G) (Fin G) ℂ => (∑ i, y i • Ξ i) * M :=
          continuous_const.matrix_mul continuous_id
        have : ContinuousAt (fun s : ℂ => (∑ i, y i • Ξ i) * Ab w196953 (Φ (s • y))) 0 :=
          h2.continuousAt.comp (f := fun s : ℂ => Ab w196953 (Φ (s • y))) h1
        exact (continuousAt_pi.1 (continuousAt_pi.1 this i)) j
      have hR := w062042 w797648
      have w214820 : (fun s : ℂ => ∑ k, w196953⁻¹ (Sum.inr i) (Sum.inl k) * (Φ (s • y) k j - T₀ k j)) =ᶠ[𝓝 0]
          fun s => s * ((∑ i, y i • Ξ i) * Ab w196953 (Φ (s • y))) i j := by
        filter_upwards [w000881] with s hs
        obtain ⟨k, -, hk⟩ := w775088 (s • y) hs
        obtain ⟨h1, h2⟩ := v233583 w196953 w617340 (Φ (s • y)) k _ hk
        have h3 : k * Ab w196953 (Φ (s • y)) = 1 := w550926 h1
        have hB : w808137 w196953 (Φ (s • y)) = s • ((∑ i, y i • Ξ i) * Ab w196953 (Φ (s • y))) := by
          calc w808137 w196953 (Φ (s • y)) = w808137 w196953 (Φ (s • y)) * (k * Ab w196953 (Φ (s • y))) := by rw [h3, Matrix.mul_one]
            _ = (w808137 w196953 (Φ (s • y)) * k) * Ab w196953 (Φ (s • y)) := by rw [Matrix.mul_assoc]
            _ = _ := by
              rw [h2]
              simp only [Pi.smul_apply, smul_eq_mul, ← smul_smul, ← Finset.smul_sum, Matrix.smul_mul]
        have w347809 : w808137 w196953 (Φ (s • y)) = w282760 w196953 (Φ (s • y) - T₀) := by
          have := w865285 w196953 T₀ (Φ (s • y) - T₀) 1
          rw [one_smul, add_sub_cancel, w632791, zero_add, one_smul] at this
          exact this
        have := congrFun (congrFun (w347809.symm.trans hB) i) j
        rw [w293389] at this
        simpa [Matrix.smul_apply, smul_eq_mul] using this
      have w456038 := hL.congr_of_eventuallyEq w214820.symm
      rw [w456038.unique hR]
      simp [w120671]
    set S : Submodule ℂ (Matrix (Fin G) (Fin G) ℂ) := Submodule.span ℂ (Set.range Ξ) with hS
    set ψ : Matrix (Fin G) (Fin G) ℂ → Matrix (Fin G) (Fin G) ℂ := fun X => w282760 w196953 X * (Ab w196953 T₀).adjugate with hψ
    set L : (Fin m → ℂ) →ₗ[ℂ] Matrix (Fin G) (Fin G) ℂ := Fintype.linearCombination ℂ Ξ with w546845
    have hL : ∀ c, L c = ∑ i, c i • Ξ i := fun c => Fintype.linearCombination_apply ℂ Ξ c
    have w041251 : LinearMap.ker L = ⊥ := by
      rw [LinearMap.ker_eq_bot']
      intro c hc
      rw [hL] at hc
      funext i
      exact Fintype.linearIndependent_iff.1 w943557 c hc i
    obtain ⟨π, hπ⟩ := LinearMap.exists_leftInverse_of_injective L w041251
    have w193989 : ∀ c, π (L c) = c := fun c => by simpa using LinearMap.congr_fun hπ c
    have w138786 : ψ Δ ∈ S := by
      by_contra hn
      have w573381 : ψ Δ - L (π (ψ Δ)) ≠ 0 := by
        intro e
        apply hn
        rw [sub_eq_zero] at e
        rw [e, hL]
        exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
      obtain ⟨i, j, hij⟩ : ∃ i j, (ψ Δ - L (π (ψ Δ))) i j ≠ 0 := by
        by_contra hc
        push_neg at hc
        exact w573381 (Matrix.ext hc)
      let φ : Matrix (Fin G) (Fin G) ℂ →ₗ[ℂ] ℂ :=
        { toFun := fun M => (M - L (π M)) i j
          map_add' := by intro x y; simp only [map_add, Matrix.sub_apply, Matrix.add_apply]; ring
          map_smul' := by intro c x; simp only [map_smul, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
            RingHom.id_apply]; ring }
      have w355382 : ∀ k, φ (Ξ k) = 0 := by
        intro k
        have e : Ξ k = L (Pi.single k 1) := by
          rw [hL]
          simp [Pi.single_apply]
        simp only [φ, LinearMap.coe_mk, AddHom.coe_mk]
        rw [e, w193989, sub_self, Matrix.zero_apply]
      have k := hΔ (v921748 w196953 φ) ⟨φ, w355382, rfl⟩
      change deriv (fun t : ℂ => w801414 (T₀ + t • Δ) (v921748 w196953 φ)) 0 = 0 at k
      rw [w197245] at k
      exact hij k
    obtain ⟨y', hy'⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).1 w138786
    set y : Fin m → ℂ := ((Ab w196953 T₀).det)⁻¹ • y' with hy
    have w742733 : ψ (Matrix.of (fderiv ℂ (fun w i j => Φ w i j) 0 y)) = ψ Δ := by
      have w417329 : ∑ i, y' i • Ξ i = w282760 w196953 Δ * (Ab w196953 T₀).adjugate := hy'
      simp only [hψ]
      rw [htan, Matrix.mul_assoc, Matrix.mul_adjugate, Matrix.mul_smul, Matrix.mul_one, ← w417329, Finset.smul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [hy, Pi.smul_apply, smul_eq_mul, smul_smul]
      rw [← mul_assoc, mul_inv_cancel₀ w057948, one_mul]
    have hinj : ∀ X X', ψ X = ψ X' → X = X' := by
      intro X X' h
      have hadj : IsUnit (Ab w196953 T₀).adjugate.det := by
        rw [Matrix.det_adjugate]
        exact isUnit_iff_ne_zero.2 (pow_ne_zero _ w057948)
      have h2 : w282760 w196953 X = w282760 w196953 X' := by
        have k := congrArg (· * ((Ab w196953 T₀).adjugate)⁻¹) h
        simpa [hψ, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hadj] using k
      have h3 : w282760 w196953 (X - X') = 0 := by rw [w917389, h2, sub_self]
      exact sub_eq_zero.1 (w212300 w196953 w617340 T₀ hcol _ h3)
    rw [hV]
    exact ⟨y, (hinj _ _ w742733).symm⟩


end w228282.w854523
