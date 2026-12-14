import Mathlib
import P.M88794
set_option autoImplicit false
noncomputable section
open Matrix Complex Filter Topology Metric
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
namespace w810138.w468798

section Calculus
variable {E E' : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
  [NormedSpace ℝ E']

private lemma w274650 {σ : Type} (f : E → σ → ℝ) (x : E)
    (hf : ∀ e, AnalyticAt ℝ (fun y => f y e) x) (P : MvPolynomial σ ℝ) :
    AnalyticAt ℝ (fun y => MvPolynomial.eval (f y) P) x := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa using analyticAt_const
  | add p q hp hq =>
    simp only [map_add]
    exact hp.add hq
  | mul_X p i hp =>
    simp only [map_mul, MvPolynomial.eval_X]
    exact hp.mul (hf i)

private lemma w748367 {σ : Type} (f : E → σ → ℝ) (x : E)
    (hf : ∀ e, AnalyticAt ℝ (fun y => f y e) x) (P : MvPolynomial σ ℝ)
    (hP : 0 < MvPolynomial.eval (f x) P) :
    AnalyticAt ℝ (fun y => Real.log (MvPolynomial.eval (f y) P)) x :=
  AnalyticAt.comp (f := fun y => MvPolynomial.eval (f y) P) (analyticAt_log hP)
    (w274650 f x hf P)

private lemma w376017 {σ : Type} (P : MvPolynomial σ ℝ) : ∃ (A : ℝ) (d : ℕ), 0 ≤ A ∧
    ∀ (x : σ → ℝ) (X : ℝ), 1 ≤ X → (∀ e, |x e| ≤ X) → |MvPolynomial.eval x P| ≤ A * X ^ d := by
  induction P using MvPolynomial.induction_on with
  | C a => exact ⟨|a|, 0, abs_nonneg a, fun x X _ _ => by simp⟩
  | add p q hp hq =>
    obtain ⟨A, d, hA, h⟩ := hp
    obtain ⟨A', d', hA', h'⟩ := hq
    refine ⟨A + A', max d d', add_nonneg hA hA', fun x X hX hx => ?_⟩
    rw [MvPolynomial.eval_add, add_mul]
    refine (abs_add_le _ _).trans (add_le_add ((h x X hX hx).trans ?_) ((h' x X hX hx).trans ?_))
    · exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hX (le_max_left d d')) hA
    · exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hX (le_max_right d d')) hA'
  | mul_X p i hp =>
    obtain ⟨A, d, hA, h⟩ := hp
    refine ⟨A, d + 1, hA, fun x X hX hx => ?_⟩
    rw [MvPolynomial.eval_mul, MvPolynomial.eval_X, abs_mul, pow_succ, ← mul_assoc]
    exact mul_le_mul (h x X hX hx) (hx i) (abs_nonneg _)
      (mul_nonneg hA (pow_nonneg (zero_le_one.trans hX) d))

variable {m n m' n' : Type} [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

private lemma w177188 (L : Matrix m n ℝ →ₗ[ℝ] Matrix m' n' ℝ) (M : Matrix m n ℝ) (i : m')
    (j : n') : L M i j = ∑ k, ∑ l, M k l * L (single k l 1) i j := by
  conv_lhs => rw [matrix_eq_sum_single M]
  have hs : ∀ k l, single k l (M k l) = M k l • single k l (1 : ℝ) := fun k l => by
    ext a b
    by_cases h : k = a ∧ l = b <;> simp_all
  simp only [hs, map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]

private lemma w049250 (L : Matrix m n ℝ →ₗ[ℝ] Matrix m' n' ℝ) (F : E → Matrix m n ℝ) (s : Set E)
    (hF : w906474 ℝ F s) : w906474 ℝ (fun x => L (F x)) s := by
  intro i j x hx
  have he : (fun y => L (F y) i j) = ∑ k, ∑ l, fun y => F y k l * L (single k l 1) i j := by
    ext y
    simp [w177188 L (F y) i j, Finset.sum_apply]
  rw [he]
  exact Finset.analyticAt_sum _ fun k _ => Finset.analyticAt_sum _ fun l _ =>
    (hF k l x hx).mul analyticAt_const

private lemma w520325 (L : Matrix m n ℝ →ₗ[ℝ] Matrix m' n' ℝ) (F : E → Matrix m n ℝ) (x v : E)
    (hF : ∀ i j, DifferentiableAt ℝ (fun y => F y i j) x) :
    w069117 ℝ (fun y => L (F y)) x v = L (w069117 ℝ F x v) := by
  ext i j
  have he : (fun y => L (F y) i j) = fun y => ∑ k, ∑ l, F y k l * L (single k l 1) i j :=
    funext fun y => w177188 L (F y) i j
  have hd : HasFDerivAt (fun y => ∑ k, ∑ l, F y k l * L (single k l 1) i j)
      (∑ k, ∑ l, L (single k l 1) i j • fderiv ℝ (fun y => F y k l) x) x :=
    HasFDerivAt.fun_sum fun k _ => HasFDerivAt.fun_sum fun l _ => (hF k l).hasFDerivAt.mul_const _
  rw [w177188 L (w069117 ℝ F x v) i j]
  simp only [w069117, of_apply, he, hd.fderiv, _root_.sum_apply,
    _root_.smul_apply, smul_eq_mul, mul_comm]

omit [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n] in
private lemma w716633 (F : E' → Matrix m n ℝ) (τ : E → E') (x v : E)
    (hF : ∀ i j, DifferentiableAt ℝ (fun y => F y i j) (τ x)) (hτ : DifferentiableAt ℝ τ x) :
    w069117 ℝ (fun y => F (τ y)) x v = w069117 ℝ F (τ x) (fderiv ℝ τ x v) := by
  ext i j
  have h := fderiv_comp x (hF i j) hτ
  simp only [w069117, of_apply]
  exact congrArg (fun T => T v) h

end Calculus

theorem w409350 : w459334 := by
  intro _ w846345 hK1 g p r _ _ _ _ R B hB
  obtain ⟨hopen, w353089, -⟩ := w846345 g
  obtain ⟨Q, hQ⟩ : ∃ Q : MvPolynomial (w768082 g × w768082 g) ℝ, Q = Matrix.det (Matrix.of fun a b : r =>
      ∑ k, ∑ l, MvPolynomial.C (B k a) * R.Hp k l * MvPolynomial.C (B l b)) := ⟨_, rfl⟩
  have w685778 : ∀ J : v460876 g ℝ,
      MvPolynomial.eval (fun e => J e.1 e.2) Q = (Bᵀ * w061024 R.Hp J * B).det := by
    intro J
    rw [hQ, RingHom.map_det, RingHom.mapMatrix_apply]
    congr 1
    ext a b
    simp [Matrix.mul_apply, Finset.sum_mul, w061024]
    rw [Finset.sum_comm]
  have hpos : ∀ v ∈ w624951 g, 0 < (Bᵀ * w061024 R.Hp (w990159 v) * B).det := fun v w573381 => by
    have h := (R.pos v w573381).conjTranspose_mul_mul_same hB
    rw [conjTranspose_eq_transpose_of_trivial] at h
    exact h.det_pos
  have w920755 : ∀ v ∈ w624951 g, ∀ i j, AnalyticAt ℝ (fun w => w061024 R.Hp (w990159 w) i j) v :=
    fun v w573381 i j => by
      simp only [w061024, of_apply]
      have h := w274650 (E := w541248 g) (fun w e => w990159 w e.1 e.2) v (fun e => w353089 e.1 e.2 v w573381)
        (R.Hp i j)
      exact h
  have key : ∀ (τ : ℂ → w541248 g) (u : ℂ), AnalyticAt ℂ τ u → τ u ∈ w624951 g →
      0 ≤ w183201 (fun z => w544925 (w061024 R.Hp (w990159 (τ z))) B) u ∧
      (w183201 (fun z => w544925 (w061024 R.Hp (w990159 (τ z))) B) u = 0 →
        ∃ C : Matrix r r ℝ, R.w832235 (w069117 ℝ (fun z => w990159 (τ z)) u 1) * B = B * C) := by
    intro τ u hτ hu
    have w000881 : ∀ᶠ z in 𝓝 u, AnalyticAt ℂ τ z ∧ τ z ∈ w624951 g :=
      hτ.eventually_analyticAt.and (hτ.continuousAt.preimage_mem_nhds (hopen.mem_nhds hu))
    have w735763 : ∀ z, AnalyticAt ℂ τ z → τ z ∈ w624951 g → ∀ i j,
        AnalyticAt ℝ (fun y => w990159 (τ y) i j) z := fun z hz hzs i j =>
      (w353089 i j (τ z) hzs).comp (hz.restrictScalars (𝕜 := ℝ))
    have hAn : w906474 ℝ (fun z => w990159 (τ z)) {u} := fun i j z hz => by
      rw [Set.mem_singleton_iff.mp hz]
      exact w735763 u hτ hu i j
    have hH : w906474 ℝ (fun z => w061024 R.Hp (w990159 (τ z))) {u} := fun i j z hz => by
      rw [Set.mem_singleton_iff.mp hz]
      exact (w920755 (τ u) hu i j).comp (hτ.restrictScalars (𝕜 := ℝ))
    have hrel : ∀ᶠ z in 𝓝 u, (w061024 R.Hp (w990159 (τ z))).PosDef ∧ ∀ w : ℂ,
        w069117 ℝ (fun y => w061024 R.Hp (w990159 (τ y))) z w =
          w061024 R.Hp (w990159 (τ z)) * w069117 ℝ (fun y => R.w832235 (w990159 (τ y))) z (I * w) := by
      filter_upwards [w000881] with z ⟨hz, hzs⟩
      refine ⟨R.pos _ hzs, fun w => ?_⟩
      have w775185 : DifferentiableAt ℝ τ z := (hz.restrictScalars (𝕜 := ℝ)).differentiableAt
      have hI : fderiv ℝ τ z (I * w) = I • fderiv ℝ τ z w := by
        rw [(hz.differentiableAt.hasFDerivAt.restrictScalars ℝ).fderiv]
        simp only [ContinuousLinearMap.coe_restrictScalars']
        rw [← smul_eq_mul, map_smul]
      rw [w716633 (fun v => w061024 R.Hp (w990159 v)) τ z w
          (fun i j => (w920755 _ hzs i j).differentiableAt) w775185, R.w107538 _ hzs,
        w520325 R.w832235 (fun y => w990159 (τ y)) z (I * w)
          (fun i j => (w735763 z hz hzs i j).differentiableAt),
        w716633 w990159 τ z (I * w) (fun i j => (w353089 i j _ hzs).differentiableAt) w775185, hI]
    have hK : w906474 ℝ (fun z => R.w832235 (w990159 (τ z))) {u} := w049250 R.w832235 _ _ hAn
    obtain ⟨h0, h1⟩ := hK1 p r _ _ B u hH hK hrel hB
    refine ⟨h0, fun hl => ?_⟩
    obtain ⟨C, hC⟩ := h1 hl
    refine ⟨C, ?_⟩
    rwa [w520325 R.w832235 (fun y => w990159 (τ y)) u 1
      (fun i j => (w735763 u hτ hu i j).differentiableAt)] at hC
  refine ⟨⟨fun v w573381 => ?_, fun τ u hτ hu => (key τ u hτ hu).1, ?_⟩,
    fun τ u hτ hu hl => (key τ u hτ hu).2 hl⟩
  ·
    have he : (fun w => w544925 (w061024 R.Hp (w990159 w)) B) =
        fun w => Real.log (MvPolynomial.eval (fun e => w990159 w e.1 e.2) Q) :=
      funext fun w => by rw [w685778]; rfl
    rw [he]
    have hp : 0 < MvPolynomial.eval (fun e => w990159 v e.1 e.2) Q := by
      rw [w685778]
      exact hpos v w573381
    have h := w748367 (E := w541248 g) (σ := w768082 g × w768082 g) (fun w e => w990159 w e.1 e.2) v
      (fun e => w353089 e.1 e.2 v w573381) Q
    exact h hp
  ·
    obtain ⟨A, d, hA, w700477⟩ := w376017 Q
    have w667311 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    refine ⟨Real.log (A + 1) / Real.log 2 + d,
      add_nonneg (div_nonneg (Real.log_nonneg (by linarith)) w667311.le) (Nat.cast_nonneg d),
      fun v w573381 X hX w513829 => ?_⟩
    have w966046 : 0 < X := by linarith
    have hb := w700477 (fun e => w990159 v e.1 e.2) X (by linarith) (fun e => w513829 e.1 e.2)
    rw [w685778] at hb
    have w345303 : Real.log 2 ≤ Real.log X := Real.log_le_log (by norm_num) hX
    have hA1 : Real.log (A + 1) ≤ Real.log (A + 1) / Real.log 2 * Real.log X := by
      rw [div_mul_eq_mul_div, le_div_iff₀ w667311]
      exact mul_le_mul_of_nonneg_left w345303 (Real.log_nonneg (by linarith))
    calc w544925 (w061024 R.Hp (w990159 v)) B = Real.log (Bᵀ * w061024 R.Hp (w990159 v) * B).det := rfl
      _ ≤ Real.log ((A + 1) * X ^ d) := by
        refine Real.log_le_log (hpos v w573381) ((le_abs_self _).trans (hb.trans ?_))
        exact mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg w966046.le d)
      _ = Real.log (A + 1) + d * Real.log X := by
        rw [Real.log_mul (by linarith) (pow_pos w966046 d).ne', Real.log_pow]
      _ ≤ (Real.log (A + 1) / Real.log 2 + d) * Real.log X := by
        rw [add_mul]
        linarith

end w810138.w468798
