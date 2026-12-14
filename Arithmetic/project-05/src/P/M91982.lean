import P.M14432

open w403962.w732699
namespace w595962

open Matrix

variable {κ ρ : Type} [Fintype κ] [DecidableEq κ] [Fintype ρ] [DecidableEq ρ] {g h : ℕ}

theorem w063349 {R : Type} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    {e : Matrix κ κ R}
    {d : R} (he : e * e = d • e) : ∃ (r : ℕ) (A : Matrix (Fin r) κ R) (B : Matrix κ (Fin r) R),
      B * A = e ∧ A * B = d • 1 ∧ ∀ m, e *ᵥ m = d • m → ∃ x, B *ᵥ x = m := by
  let S := LinearMap.eqLocus e.mulVecLin (d • LinearMap.id)
  obtain ⟨r, b⟩ := Submodule.basisOfPid (Pi.basisFun R κ) S
  have mem (x) : e.mulVecLin x ∈ S := show e *ᵥ e *ᵥ x = d • e *ᵥ x by
    rw [mulVec_mulVec, he, smul_mulVec]
  let a : (κ → R) →ₗ[R] (Fin r → R) := b.equivFun.toLinearMap ∘ₗ e.mulVecLin.codRestrict S mem
  let c : (Fin r → R) →ₗ[R] (κ → R) := S.subtype ∘ₗ b.equivFun.symm.toLinearMap
  refine ⟨r, LinearMap.toMatrix' a, LinearMap.toMatrix' c, ext_iff_mulVec.2 fun x => ?_,
    ext_iff_mulVec.2 fun x => ?_,
    fun m hm => ⟨b.equivFun ⟨m, hm⟩, ?_⟩⟩
  · rw [← mulVec_mulVec, LinearMap.toMatrix'_mulVec, LinearMap.toMatrix'_mulVec]
    exact congrArg Subtype.val (b.equivFun.symm_apply_apply _)
  · rw [← mulVec_mulVec, LinearMap.toMatrix'_mulVec, LinearMap.toMatrix'_mulVec, smul_mulVec,
      one_mulVec]
    have : e.mulVecLin.codRestrict S mem (c x) = d • b.equivFun.symm x :=
      Subtype.ext (b.equivFun.symm x).2
    exact (congrArg b.equivFun this).trans (by rw [map_smul, LinearEquiv.apply_symm_apply])
  · rw [LinearMap.toMatrix'_mulVec]
    exact congrArg Subtype.val (b.equivFun.symm_apply_apply _)

omit [DecidableEq κ] in
private theorem w836993.w965061 {P : Matrix (Fin g) κ ℂ} {j} (p : w836993 P j) :
    Fintype.card κ = g + g := by
  simpa [Module.finrank_pi_fintype, mul_two] using (LinearEquiv.ofBijective
    (P.mulVecLin.restrictScalars ℝ ∘ₗ Complex.ofRealCLM.toLinearMap.compLeft κ) p.2).finrank_eq

omit [DecidableEq κ] in
theorem w836993.v243971 {P : Matrix (Fin g) κ ℂ} {j} (p : w836993 P j) {A : Matrix ρ κ ℝ}
    {B : Matrix κ ρ ℝ}
    {M : Matrix (Fin g) (Fin h) ℂ} {Q : Matrix (Fin h) (Fin g) ℂ} (AB : A * B = 1) (w762839 : Q * M = 1)
    (he : P * B.map Complex.ofReal * A.map Complex.ofReal = M * (Q * P)) :
    w836993 (Q * P * B.map Complex.ofReal) (A * j * B) ∧ B * (A * j * B) = j * B ∧
      M * (Q * P * B.map Complex.ofReal) = P * B.map Complex.ofReal := by
  have cast {α β : Type} [Fintype β] (X : Matrix α β ℝ) (x : β → ℝ) :
      X.map ((↑) : ℝ → ℂ) *ᵥ (fun i => (x i : ℂ)) = fun i => ((X *ᵥ x) i : ℂ) := by
    ext; simp [mulVec, dotProduct]
  have image : M * (Q * P * B.map Complex.ofReal) = P * B.map Complex.ofReal := by
    rw [← Matrix.mul_assoc, ← he, Matrix.mul_assoc, ← w132942, AB, Matrix.map_one _ rfl rfl,
      Matrix.mul_one]
  have keep : B * (A * j * B) = j * B := p.v193183 (by
    rw [w132942, w132942, w132942, w132942, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, ← Matrix.mul_assoc P, he, p.1, Matrix.mul_assoc M, Matrix.mul_assoc Q,
        p.1, Matrix.mul_smul,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_assoc, image])
  refine ⟨⟨?_, fun x y hxy => ?_, fun z => ?_⟩, keep, image⟩
  · rw [Matrix.mul_assoc, ← w132942, keep, w132942, ← Matrix.mul_assoc,
      Matrix.mul_assoc Q, p.1,
      Matrix.mul_smul, Matrix.smul_mul]
  · have := congrArg (M *ᵥ ·) hxy
    simp only [mulVec_mulVec, image] at this
    simp only [← mulVec_mulVec, cast] at this
    simpa [AB] using congrArg (A *ᵥ ·) (p.2.1 this)
  · obtain ⟨y, hy⟩ := p.2.2 (M *ᵥ z)
    refine ⟨A *ᵥ y, ?_⟩
    beta_reduce at hy ⊢
    rw [← cast, mulVec_mulVec, Matrix.mul_assoc Q, Matrix.mul_assoc Q, he, ← Matrix.mul_assoc, w762839,
      Matrix.one_mul,
      ← mulVec_mulVec, hy, mulVec_mulVec, w762839, one_mulVec]

theorem w147610 {K : Type} [Field K] [CharZero K] (i : K →+* ℂ)
    {Ω N : Matrix (Fin g) (Fin g) ℂ}
    (w976298 : w021954 Ω) {d : ℤ} (d₀ : d ≠ 0) {e : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℤ}
      (he : e * e = d • e)
    (hN : w382696 Ω * e.map ((↑) : ℤ → ℂ) = (d : ℂ) • (N * w382696 Ω)) :
    ∃ h ≤ g, ∃ (W : Matrix (Fin h) (Fin h) ℂ) (M : Matrix (Fin g) (Fin h) ℂ)
      (Φ : Matrix (Fin g ⊕ Fin g) (Fin h ⊕ Fin h) K) (Ψ : Matrix (Fin h ⊕ Fin h) (Fin g ⊕ Fin g) K),
        w021954 W ∧
      w382696 Ω * Φ.map i = M * w382696 W ∧ Φᵀ * -J (Fin g) K * Φ = -J (Fin h) K ∧
      (d : K) • (Φ * Ψ) = e.map (↑) ∧ Ψ * Φ = 1 ∧
      ∀ x (m : _ → ℤ), Φ *ᵥ x = (↑) ∘ m → ∃ m' : _ → ℤ, x = (↑) ∘ m' := by
  have scale (R : Type) [CommRing R] {α β : Type} (X : Matrix α β ℤ) :
      (d • X).map ((↑) : ℤ → R) = (d : R) • X.map (↑) := by
    ext; simp
  have w582474 (n : ℕ) : (-J (Fin n) ℤ).map ((↑) : ℤ → K) = -J (Fin n) K := by
    rw [← map_J _ (Int.castRingHom K)]; ext; simp
  have w849597 : (d : ℂ) ≠ 0 := Int.cast_ne_zero.2 d₀
  have w214359 : (d : ℝ) ≠ 0 := Int.cast_ne_zero.2 d₀
  have w635076 : (d : K) ≠ 0 := Int.cast_ne_zero.2 d₀
  have idem : N * N = (1 : ℂ) • N := by
    have := congrArg (· * e.map ((↑) : ℤ → ℂ)) hN
    beta_reduce at this
    rw [Matrix.mul_assoc, ← w357599, he, scale, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_assoc, hN,
      Matrix.mul_smul] at this
    simpa using (congrArg toCols₂ (smul_right_injective _ w849597 (smul_right_injective _ w849597 this))).symm
  obtain ⟨h, Q, M, w919769, w762839, -⟩ := w063349 idem
  obtain ⟨r, A, B, w418024, AB, w069986⟩ := w063349 he
  obtain ⟨j, p, principal⟩ := w974556 w976298
  have w081887 : ((d : ℝ)⁻¹ • A.map ((↑) : ℤ → ℝ)) * B.map ((↑) : ℤ → ℝ) = 1 := by
    rw [Matrix.smul_mul, ← w357599, AB, scale, inv_smul_smul₀ w214359,
      Matrix.map_one _ Int.cast_zero Int.cast_one]
  obtain ⟨p', keep, image⟩ :=
    p.v243971 w081887 (w762839.trans (one_smul _ _)) (smul_right_injective _ w849597 (by
    beta_reduce
    rw [← Matrix.mul_assoc, w919769, ← hN, ← w418024, w357599, w715680, ← Matrix.mul_assoc,
      ← Matrix.mul_smul]
    congr 1
    ext
    simp [w849597]))
  have pos : ((((d : ℝ)⁻¹ • A.map ((↑) : ℤ → ℝ)) * j * B.map ((↑) : ℤ → ℝ))ᵀ *
      (Bᵀ * -J (Fin g) ℤ * B).map ((↑) : ℤ → ℝ)).PosDef := by
    have := principal.positive.conjTranspose_mul_mul_same (B := B.map ((↑) : ℤ →
      ℝ)) fun x y hxy => by
      simpa only [mulVec_mulVec, w081887, one_mulVec] using congrArg (((d : ℝ)⁻¹ • A.map ((↑) : ℤ →
        ℝ)) *ᵥ ·) hxy
    rwa [conjTranspose_eq_transpose_of_trivial, ← Matrix.mul_assoc, ← transpose_mul, ← keep,
      transpose_mul,
      Matrix.mul_assoc, Matrix.mul_assoc, ← transpose_map, ← w357599, ← w357599,
      ← Matrix.mul_assoc Bᵀ] at this
  obtain ⟨W, T, C, hW, -, hP, hC⟩ := w756920 p' (by
    rw [transpose_mul, transpose_mul, transpose_transpose, principal.alternating, Matrix.neg_mul,
      Matrix.mul_neg,
      Matrix.mul_assoc]) pos
  have det : IsUnit ((Bᵀ * -J (Fin g) ℤ * B).map ((↑) : ℤ → K)).det := by
    have := pos.det_pos.ne'
    rw [det_mul, mul_ne_zero_iff, ← Int.cast_det, Int.cast_ne_zero] at this
    rw [← Int.cast_det]
    exact (Int.cast_ne_zero.2 this.2).isUnit
  obtain ⟨D, w671894⟩ : ∃ D : Matrix (Fin r) _ K, D * C.map ((↑) : ℤ → K) = 1 :=
    ⟨((Bᵀ * -J (Fin g) ℤ * B).map ((↑) : ℤ → K))⁻¹ * (Cᵀ * -J (Fin h) ℤ).map ((↑) : ℤ → K), by
    rw [Matrix.mul_assoc, ← w357599, hC, nonsing_inv_mul _ det]⟩
  have w359147 : C.map ((↑) : ℤ → K) * D = 1 :=
    (mul_eq_one_comm_of_equiv (Fintype.equivOfCardEq (by simpa using p'.w965061))).1 w671894
  have back : C.map ((↑) : ℤ → K) * ((d : K)⁻¹ • A.map ((↑) : ℤ → K)) * B.map ((↑) : ℤ →
    K) = C.map (↑) := by
    rw [Matrix.mul_assoc, Matrix.smul_mul, ← w357599, AB, scale, inv_smul_smul₀ w635076,
      Matrix.map_one _ Int.cast_zero Int.cast_one, Matrix.mul_one]
  have inv : C.map ((↑) : ℤ → K) * ((d : K)⁻¹ • A.map ((↑) : ℤ → K)) * (B.map ((↑) : ℤ →
    K) * D) = 1 := by
    rw [← Matrix.mul_assoc, back, w359147]
  refine ⟨h, ?_, W, M * T, _, _, hW, ?_, ?_, ?_, inv, fun x m hm => ?_⟩
  · simpa [w762839] using (rank_mul_le_left Q M).trans (rank_le_card_width Q)
  · have cast {α : Type} (X : Matrix α (Fin r) ℤ) :
        (X.map ((↑) : ℤ → K) * D).map i = X.map ((↑) : ℤ → ℂ) * D.map i := by
      ext; simp [mul_apply]
    rw [w715680] at image hP
    rw [cast, ← Matrix.mul_assoc, ← image, ← hP, Matrix.mul_assoc, Matrix.mul_assoc,
      Matrix.mul_assoc, ← cast, w359147,
      Matrix.map_one _ i.map_zero i.map_one, Matrix.mul_one, Matrix.mul_assoc]
  · have := congrArg (Dᵀ * ·.map ((↑) : ℤ → K) * D) hC
    simp only [w357599, w582474, transpose_map, Matrix.mul_assoc, w359147] at this
    rw [← Matrix.mul_assoc, ← transpose_mul, w359147, transpose_one, Matrix.one_mul,
      Matrix.mul_one] at this
    simp only [this, transpose_mul, Matrix.mul_assoc]
  · rw [Matrix.mul_assoc, ← Matrix.mul_assoc D, w671894, Matrix.one_mul, Matrix.mul_smul,
      smul_inv_smul₀ w635076,
      ← w357599, w418024]
  · obtain ⟨y, rfl⟩ := w069986 m ((Int.cast_injective (α := K)).comp_left (by
      beta_reduce
      rw [← w735170, show ((↑) : ℤ → K) ∘ (d • m) = (d : K) • ((↑) ∘ m) by
        ext; simp, ← hm,
        mulVec_mulVec, ← Matrix.mul_assoc, ← w357599, ← w418024, Matrix.mul_assoc B, AB,
          Matrix.mul_smul,
        Matrix.mul_one, scale, Matrix.smul_mul, smul_mulVec]))
    refine ⟨C *ᵥ y, ?_⟩
    rw [← one_mulVec x, ← inv, ← mulVec_mulVec, hm, ← w735170, mulVec_mulVec,
      back,
      w735170]

end w595962
