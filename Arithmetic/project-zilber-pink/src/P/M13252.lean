import Mathlib

set_option autoImplicit false
noncomputable section
namespace w581521.v855993
open Matrix Polynomial
open NormedSpace (exp)
open scoped ComplexOrder
variable {n : ℕ}

theorem w310956 (T : Subgroup ℂˣ) (hT : ∀ u ∈ T, ∀ d, 0 < d → u ^ d = 1 → u = 1) {S : Set ℂ} (hS : S.Finite)
    (h : ∀ x ∈ S, ∃ u ∈ T, ↑u = x) : ∃ φ : ℂ → ℂ, ∀ x ∈ S, Complex.exp (φ x) = x ∧ φ x⁻¹ = -φ x ∧ ∀ y ∈ S, φ (x * y) = φ x + φ y := by
  let ι : Additive ℂˣ → ℂ := fun u => u.toMul
  have hι : Function.Injective ι := Units.val_injective.comp Additive.toMul.injective
  let N := Submodule.span ℤ (ι ⁻¹' S)
  have : Module.Finite ℤ N := Module.Finite.span_of_finite ℤ (hS.preimage hι.injOn)
  have le : N ≤ T.toAddSubgroup.toIntSubmodule := Submodule.span_le.2 fun u hu => by
    obtain ⟨v, w573381, e⟩ := h _ hu
    obtain rfl : v = u.toMul := Units.ext e
    exact w573381
  have : Module.IsTorsionFree ℤ N := Module.IsTorsionFree.of_smul_eq_zero fun r m e => or_iff_not_imp_left.2 fun z =>
    Subtype.ext (hT _ (le m.2) r.natAbs (Int.natAbs_pos.2 z) (pow_natAbs_eq_one.2 (congrArg Subtype.val e)))
  let E : ℂ →+ Additive ℂˣ := AddMonoidHom.mk' (fun x => Additive.ofMul (Units.mk0 _ (Complex.exp_ne_zero x))) fun a b =>
    hι (Complex.exp_add a b)
  obtain ⟨χ, hχ⟩ := Module.projective_lifting_property E.toIntLinearMap N.subtype fun u =>
    ⟨Complex.log (ι u), hι (Complex.exp_log u.toMul.ne_zero)⟩
  have ex := (hι.comp (Subtype.val_injective (p := (· ∈ N)))).extend_apply χ 0
  have m : ∀ x ∈ S, ∃ u : N, ι u = x := fun x hx => let ⟨v, _, e⟩ := h x hx
    ⟨⟨Additive.ofMul v, Submodule.subset_span (show ↑v ∈ S from e ▸ hx)⟩, e⟩
  refine ⟨Function.extend (ι ∘ Subtype.val) χ 0, fun x hx => ?_⟩
  obtain ⟨u, rfl⟩ := m x hx
  refine ⟨(congrArg _ (ex u)).trans (congrArg ι (LinearMap.congr_fun hχ u)), ?_, fun y hy => ?_⟩
  · exact (congrArg _ (Units.val_inv_eq_inv_val _).symm).trans ((ex (-u)).trans ((map_neg χ u).trans (congrArg _ (ex u).symm)))
  · obtain ⟨v, rfl⟩ := m y hy
    exact (ex (u + v)).trans ((map_add χ u v).trans (congrArg₂ _ (ex u).symm (ex v).symm))

variable {c c' Q : Matrix (Fin n) (Fin n) ℂ} {a : ℂ} {v : Fin n → ℂ}
theorem w468006 {R : Type} [CommRing R] [Algebra R ℂ] (h : c *ᵥ v = a • v) (p : R[X]) : aeval c p *ᵥ v = aeval a p • v := by
  induction p using Polynomial.induction_on with
  | C r => simp [Algebra.algebraMap_eq_smul_one, smul_mulVec]
  | add p q hp hq => simp [add_mulVec, hp, hq, add_smul]
  | monomial k r hk => rw [pow_succ, ← mul_assoc, map_mul, map_mul (aeval a), aeval_X, aeval_X, ← mulVec_mulVec, h, mulVec_smul,
      hk, smul_smul, mul_comm]
def w820043 (c : Matrix (Fin n) (Fin n) ℂ) : Set ℂ := {a | ∃ v ≠ 0, c *ᵥ v = a • v}
theorem w497158 (c : Matrix (Fin n) (Fin n) ℂ) : (w820043 c).Finite := (Module.End.finite_hasEigenvalue (mulVecLin c)).subset
  fun _ ⟨_, z, e⟩ => Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.2 e, z⟩
theorem w249014 (c : Matrix (Fin n) (Fin n) ℂ) (φ : ℂ → ℂ) :
    ∃ δ : Matrix (Fin n) (Fin n) ℂ, ∀ a v, c *ᵥ v = a • v → δ *ᵥ v = φ a • v := by
  classical
  refine ⟨aeval c (Lagrange.interpolate (w497158 c).toFinset id φ), fun a v e => ?_⟩
  by_cases z : v = 0
  · simp [z]
  · rw [w468006 e, coe_aeval_eq_eval]
    exact congrArg (· • v) (Lagrange.eval_interpolate_at_node φ (Set.injOn_id _) ((w497158 c).mem_toFinset.2 ⟨v, z, e⟩))
def v593690 (c : Matrix (Fin n) (Fin n) ℂ) : Prop := ∀ {M : Type} [AddCommGroup M] (f g : (Fin n → ℂ) → M),
  (∀ u v, f (u + v) = f u + f v) → (∀ u v, g (u + v) = g u + g v) → (∀ a ∈ w820043 c, ∀ v, c *ᵥ v = a • v → f v = g v) → ∀ v, f v = g v
theorem v593690.ext (d : v593690 c) {A B : Matrix (Fin n) (Fin n) ℂ} (h : ∀ a ∈ w820043 c, ∀ v, c *ᵥ v = a • v → A *ᵥ v = B *ᵥ v) : A = B :=
  mulVec_injective (funext (d _ _ (mulVec_add A) (mulVec_add B) h))
theorem w080459 (hQ : Q.PosDef) (h : cᴴ * Q = Q * c') (e : c' *ᵥ c *ᵥ v = 0) : c *ᵥ v = 0 := by_contra fun z => by
  have := hQ.dotProduct_mulVec_pos z
  rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec _ cᴴ, h, ← mulVec_mulVec, e] at this
  simp at this
theorem v666667 (hQ : Q.PosDef) (h : cᴴ * Q = Q * c') (k : c * c' = c' * c) :
    (∀ (a : ℂ) v, c *ᵥ v = a • v → c' *ᵥ v = star a • v) ∧ v593690 c := by
  have h1 : ∀ a : ℂ, (c - a • 1)ᴴ * Q = Q * (c' - star a • 1) := fun a => by simp [sub_mul, mul_sub, h]
  have h2 : ∀ (a : ℂ) v, (c - a • 1) *ᵥ v = 0 → (c' - star a • 1) *ᵥ v = 0 := fun a v e => w080459 hQ (c' := c - a • 1) (by
    have := congrArg conjTranspose (h1 a)
    rwa [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hQ.1, eq_comm] at this) (by
    rw [mulVec_mulVec, show (c - a • 1) * (c' - star a • 1) = (c' - star a • 1) * (c - a • 1) by
      simp only [sub_mul, mul_sub, k, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]; module, ← mulVec_mulVec, e, mulVec_zero])
  have h3 : ∀ (A : Matrix (Fin n) (Fin n) ℂ) (a : ℂ) v, (A - a • 1) *ᵥ v = 0 ↔ A *ᵥ v = a • v := fun A a v => by
    rw [sub_mulVec, smul_mulVec, one_mulVec, sub_eq_zero]
  refine ⟨fun a v e => (h3 _ _ _).1 (h2 a v ((h3 _ _ _).2 e)), fun f g hf hg H v => ?_⟩
  have z : f 0 = g 0 := (map_zero (AddMonoidHom.mk' f hf)).trans (map_zero (AddMonoidHom.mk' g hg)).symm
  refine Submodule.iSup_induction _ (motive := fun v => f v = g v) (Module.End.iSup_maxGenEigenspace_eq_top (mulVecLin c) ▸
    Submodule.mem_top (x := v)) (fun a v m => ?_) z fun u v p q => by rw [hf, hg, p, q]
  obtain ⟨j, hj⟩ := (Module.End.mem_maxGenEigenspace _ _ _).1 m
  have : (c - a • 1) *ᵥ v = 0 := by
    clear m
    induction j generalizing v with
    | zero => rw [show v = 0 from hj, mulVec_zero]
    | succ j ih =>
      rw [pow_succ, Module.End.mul_apply] at hj
      refine w080459 hQ (h1 a) (h2 a _ (ih _ (Eq.trans (congrArg _ ?_) hj)))
      simp [sub_mulVec, smul_mulVec]
  by_cases o : v = 0
  exacts [o ▸ z, H a ⟨v, o, (h3 _ _ _).1 this⟩ v ((h3 _ _ _).1 this)]

theorem w945515 {𝔸 : Type} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] [FiniteDimensional ℝ 𝔸] (A B c : 𝔸)
    (l : 𝔸 →ₗ[ℝ] ℝ) (h : ∀ t : ℝ, l c ≤ l (exp (t • A) * c * exp (t • B))) : l (A * c + c * B) = 0 := by
  have d := (LinearMap.toContinuousLinearMap l).hasFDerivAt.comp_hasDerivAt (0 : ℝ)
    (((hasDerivAt_exp_smul_const A (0 : ℝ)).mul_const c).mul (hasDerivAt_exp_smul_const B (0 : ℝ)))
  simpa using IsLocalMin.hasDerivAt_eq_zero (Filter.Eventually.of_forall fun t => by simpa using h t) d
section
open scoped Matrix.Norms.Operator
variable {K : Type} [RCLike K]
theorem w057009 (A B c : Matrix (Fin n) (Fin n) K) (l : Matrix (Fin n) (Fin n) K →ₗ[ℝ] ℝ)
    (h : ∀ t : ℝ, l c ≤ l (exp (t • A) * c * exp (t • B))) : l (A * c + c * B) = 0 := w945515 A B c l h
theorem w993479 {g A B : Matrix (Fin n) (Fin n) K} (h : g * A = B * g) : g * exp A = exp B * g := SemiconjBy.exp_right h
theorem w681559 : Continuous (exp : Matrix (Fin n) (Fin n) K → _) := NormedSpace.exp_continuous
theorem w241497 {K' : Type} [RCLike K'] (f : K →+* K') (hf : Continuous f) (A : Matrix (Fin n) (Fin n) K) :
    (exp A).map f = exp (A.map f) := NormedSpace.map_exp f.mapMatrix (continuous_id.matrix_map hf) A
theorem w790402 (h : c *ᵥ v = a • v) : exp c *ᵥ v = Complex.exp a • v := by
  have := w993479 (g := of fun i _ => v i) (A := diagonal fun _ => a) (B := c) (by
    ext i j; rw [mul_diagonal, mul_comm]; exact (congrFun h i).symm)
  ext i
  have e := congrFun (congrFun this i) i
  rw [exp_diagonal, mul_diagonal, Pi.exp_def, ← Complex.exp_eq_exp_ℂ, mul_comm] at e
  exact e.symm
end
theorem w888493 (hQ : Q.PosDef) (R : ℝ) {S : Set (Fin n → ℂ)} (hS : IsClosed S) (b : ∀ v ∈ S, (star v ⬝ᵥ Q *ᵥ v).re ≤ R) :
    IsCompact S := by
  obtain ⟨m, m0, hm⟩ := (isCompact_sphere (0 : Fin n → ℂ) 1).exists_forall_le' (f := fun v => (star v ⬝ᵥ Q *ᵥ v).re) (a := 0)
    (Complex.continuous_re.comp (continuous_star.dotProduct (continuous_const.matrix_mulVec continuous_id))).continuousOn
    fun v w573381 => (Complex.pos_iff.1 (hQ.dotProduct_mulVec_pos (by rintro rfl; simp at w573381))).1
  refine Metric.isCompact_of_isClosed_isBounded hS (isBounded_iff_forall_norm_le.2 ⟨√(R / m), fun v w573381 => ?_⟩)
  by_cases z : v = 0
  · simp [z]
  have n0 := norm_pos_iff.2 z
  have := hm (‖v‖⁻¹ • v) (by simp [norm_smul, n0.ne'])
  simp only [star_smul, star_trivial, mulVec_smul, smul_dotProduct, dotProduct_smul, Complex.smul_re, smul_eq_mul] at this
  rw [le_inv_mul_iff₀ n0, le_inv_mul_iff₀ n0] at this
  exact Real.le_sqrt_of_sq_le ((le_div_iff₀ m0).2 (by linarith [b v w573381]))
end w581521.v855993
