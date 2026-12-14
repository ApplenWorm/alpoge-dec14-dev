import P.M38380

set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace w581521.w367924
open Matrix Polynomial Module NumberField

variable {ι K : Type} [Fintype ι] [DecidableEq ι] [Field K]
theorem w216860 {A : Matrix ι ι K} (h : IsIntegral ℤ A) : IsIntegral ℤ A.trace := by
  let φ := (algebraMap K (AlgebraicClosure K)).toIntAlgHom
  rw [← isIntegral_algHom_iff φ φ.toRingHom.injective, AddMonoidHom.map_trace, trace_eq_sum_roots_charpoly]
  obtain ⟨p, p1, p2⟩ := h.map φ.mapMatrix
  refine IsIntegral.multiset_sum fun μ m => ⟨p, p1, ?_⟩
  have := spectrum.subset_polynomial_aeval _ (p.map (algebraMap ℤ _)) ⟨μ, mem_spectrum_iff_isRoot_charpoly.2 (isRoot_of_mem_roots m), rfl⟩
  rw [aeval_map_algebraMap, show aeval (A.map φ) p = 0 from p2, spectrum.mem_iff, sub_zero] at this
  exact by_contra fun z => this ((Ne.isUnit ((eval_map _ μ).trans_ne z)).map _)
variable [NumberField K]
theorem w306086 {V : Type} [AddCommGroup V] [Module ℚ V] [Module K V] [FiniteDimensional K V] (f : V →ₗ[K] V) :
    LinearMap.trace ℚ V (f.restrictScalars ℚ) = Algebra.trace ℚ K (LinearMap.trace K V f) := by
  rw [LinearMap.trace_eq_matrix_trace ℚ ((finBasis ℚ K).smulTower (finBasis K V)), LinearMap.trace_eq_matrix_trace K (finBasis K V),
    Matrix.trace, Matrix.trace, map_sum, Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Algebra.trace_eq_matrix_trace (finBasis ℚ K), Matrix.trace]
  simp [LinearMap.toMatrix_apply, Algebra.leftMulMatrix_eq_repr_mul, mul_comm]
theorem w851313 (ρ : K →+* Matrix ι ι ℚ) {M : Matrix ι ι ℚ} (i : IsIntegral ℤ M) (c : ∀ x, ρ x * M = M * ρ x) :
    ∃ t, IsIntegral ℤ t ∧ ∀ x, (ρ x * M).trace = Algebra.trace ℚ K (x * t) := by
  letI : Module K (ι → ℚ) := Module.compHom _ ((toLinAlgEquiv' (R := ℚ) (n := ι)).toRingEquiv.toRingHom.comp ρ)
  have : FiniteDimensional K (ι → ℚ) := Module.Finite.right ℚ K _
  let f : End K (ι → ℚ) := ⟨M.mulVecLin.toAddHom, fun x v => show M *ᵥ ρ x *ᵥ v = ρ x *ᵥ M *ᵥ v by
    rw [mulVec_mulVec, mulVec_mulVec, c]⟩
  let r : End K (ι → ℚ) →+* End ℚ (ι → ℚ) := ⟨⟨⟨fun g => g.restrictScalars ℚ, rfl⟩, fun _ _ => rfl⟩, rfl, fun _ _ => rfl⟩
  refine ⟨LinearMap.trace K _ f, ?_, fun x => ?_⟩
  · rw [LinearMap.trace_eq_matrix_trace K (finBasis K _)]
    exact w216860 (((isIntegral_algHom_iff r.toIntAlgHom (LinearMap.restrictScalars_injective ℚ)).1
      (i.map (toLinAlgEquiv' (R := ℚ) (n := ι)).toRingEquiv.toRingHom.toIntAlgHom)).map
        (LinearMap.toMatrixAlgEquiv (finBasis K _)).toRingEquiv.toRingHom.toIntAlgHom)
  · rw [← smul_eq_mul x, ← map_smul, ← w306086, ← trace_toLin'_eq]
    exact congrArg _ (LinearMap.ext fun v => (mulVec_mulVec _ _ _).symm)
theorem w875185 (Δ : ℤ) (h : ∀ ξ : K, (∀ t, IsIntegral ℤ t → ∃ z : ℤ, Algebra.trace ℚ K (ξ * t) = z) → IsIntegral ℤ (Δ • ξ)) :
    discr K ∣ Δ ^ finrank ℚ K := by
  classical
  let β := integralBasis K
  have q : ∀ t, IsIntegral ℤ t → ∃ z : _ → ℤ, t = ∑ j, (z j : ℚ) • β j := fun t a => ⟨(RingOfIntegers.basis K).repr ⟨t, a⟩,
    (β.sum_repr t).symm.trans (Finset.sum_congr rfl fun j _ => congrArg (· • _) (integralBasis_repr_apply K ⟨t, a⟩ j))⟩
  choose A hA using fun i => q _ (h (β.traceDual i) fun t a => (q t a).elim fun z e => ⟨z i, by
    simp [e, Finset.mul_sum, β.trace_traceDual_mul, -Int.cast_smul_eq_zsmul]⟩)
  have : (Int.castRingHom ℚ).mapMatrix (of A) * Algebra.traceMatrix ℚ β = (Δ : ℚ) • 1 := by
    ext i k
    have := congrArg (fun x => Algebra.trace ℚ K (x * β k)) (hA i)
    simp only [smul_mul_assoc, map_zsmul, β.trace_traceDual_mul, Finset.sum_mul, map_sum, map_smul] at this
    simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply]
    exact this.symm.trans (by simp [eq_comm])
  have := congrArg det this
  rw [det_mul, ← RingHom.map_det, ← Algebra.discr_def, ← coe_discr, det_smul, det_one, mul_one, ← finrank_eq_card_basis β] at this
  exact ⟨(of A).det, Int.cast_injective (α := ℚ) (by rw [Int.cast_mul, mul_comm, Int.cast_pow]; exact this.symm)⟩
theorem w623419 (ρ : K →+* Matrix ι ι ℚ) (x : K) {P P' : Matrix ι ι ℝ} {d : ι → ℝ} (e : P * P' = 1)
    (h : (ρ x).map (algebraMap ℚ ℝ) * P = P * diagonal d) (i : ι) : ∃ φ : K →+* ℂ, φ x = d i := by
  refine (Embeddings.range_eval_eq_rootSet_minpoly K ℂ x).ge ((mem_rootSet_of_ne (minpoly.ne_zero_of_finite ℚ x)).2 ?_)
  have := (w559517 e h (p := (minpoly ℚ x).map (algebraMap ℚ ℝ))).1 (by
    rw [← w149089, show aeval (ρ x) _ = ρ _ from aeval_algHom_apply ρ.toRatAlgHom x _, minpoly.aeval, map_zero,
      Matrix.map_zero _ (map_zero _)]) i
  rw [eval_map_algebraMap] at this
  exact (aeval_algHom_apply Complex.ofRealHom.toRatAlgHom _ _).trans (by rw [this, map_zero])
theorem w213170 {P P' : Matrix ι ι ℝ} {d : ι → ℝ} (e : P * P' = 1) {B : ℝ} (b : ∀ i, |d i| ≤ B) (v : ι → ℝ) :
    ((P * diagonal d * P') *ᵥ v) ⬝ᵥ (P'ᵀ * P') *ᵥ (P * diagonal d * P') *ᵥ v ≤ B ^ 2 * (v ⬝ᵥ (P'ᵀ * P') *ᵥ v) := by
  have : ∀ w, w ⬝ᵥ (P'ᵀ * P') *ᵥ w = ∑ i, (P' *ᵥ w) i ^ 2 := fun w => by
    rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]; simp [dotProduct, sq]
  rw [this, this, mulVec_mulVec, ← mul_assoc, ← mul_assoc, mul_eq_one_comm.1 e, one_mul, ← mulVec_mulVec, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [mulVec_diagonal, mul_pow, ← sq_abs (d i)]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (b i) 2) (sq_nonneg _)
theorem v764192 {X e N a δ : ℕ} (h : e ≤ N) (a1 : a ≤ X) (d : δ ≤ a ^ e) : a * (δ * 2 ^ e + 2) ^ e ≤ (X + 2) ^ (1 + (2 * N + 2) * N) := by
  have p : 0 < (X + 2) ^ (2 * e) := by positivity
  have : δ * 2 ^ e ≤ (X + 2) ^ (2 * e) := by
    rw [two_mul, pow_add]; exact Nat.mul_le_mul (d.trans (Nat.pow_le_pow_left (by omega) e)) (Nat.pow_le_pow_left (by omega) e)
  have : δ * 2 ^ e + 2 ≤ (X + 2) ^ (2 * e + 2) := by rw [pow_add]; nlinarith [Nat.zero_le ((X + 2) ^ (2 * e) * X), Nat.zero_le ((X + 2) ^ (2 * e) * X ^ 2)]
  rw [pow_add, pow_one]
  exact Nat.mul_le_mul (by omega) ((Nat.pow_le_pow_left this e).trans ((pow_mul _ _ _).ge.trans
    (Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul (by omega) h))))

end w581521.w367924
