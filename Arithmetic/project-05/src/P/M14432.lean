import P.M49019

section

open w403962.w732699
namespace w595962

open Matrix

variable {κ : Type} [Fintype κ] [DecidableEq κ] {j : Matrix κ κ ℝ} {E e : Matrix κ κ ℤ}
    {N t k g : ℕ}

private theorem w331119 (alt : Eᵀ = -E) (h0 : E ≠ 0) : ∃ a b : κ → ℤ,
    Module.finrank ℝ (LinearMap.ker (E.map ((↑) : ℤ → ℝ)).mulVecLin) + 2 ≤
      Module.finrank ℝ (LinearMap.ker ((E - (vecMulVec a b - vecMulVec b a)).map ((↑) : ℤ →
        ℝ)).mulVecLin) := by
  obtain ⟨x, z, hz⟩ : ∃ x z, E x z ≠ 0 := by
    by_contra! h
    exact h0 (Matrix.ext h)
  have al : ∀ u v, E v u = -E u v := fun u v => congrFun₂ alt u v
  have w351761 : E x x = 0 := by linarith [al x x]
  obtain ⟨y, hy⟩ := Finset.gcd_eq_sum_mul Finset.univ (E x)
  choose a ha using fun v => Finset.gcd_dvd (f := E x) (Finset.mem_univ v)
  generalize Finset.univ.gcd (E x) = d at hy ha
  have d0 : d ≠ 0 := fun h => hz (by rw [ha, h, zero_mul])
  have w273546 : a x = 0 := (mul_eq_zero.1 ((ha x).symm.trans w351761)).resolve_left d0
  have ay : a ⬝ᵥ y = 1 := mul_left_cancel₀ d0 (by
    rw [mul_one, dotProduct, Finset.mul_sum]
    exact (hy.trans (Finset.sum_congr rfl fun v _ => by rw [ha, mul_assoc])).symm)
  let b : κ → ℤ := y ᵥ* E
  have hb : E *ᵥ y = -b := by rw [← neg_neg E, ← alt, neg_mulVec, mulVec_transpose]
  have w312836 : b ⬝ᵥ y = 0 := by
    have : b ⬝ᵥ y = y ⬝ᵥ E *ᵥ y := (dotProduct_mulVec _ _ _).symm
    rw [hb, dotProduct_neg, dotProduct_comm y] at this
    linarith
  have w279451 : b x = -d := by
    have := congrFun hb x
    rw [Pi.neg_apply, mulVec, dotProduct, ← hy] at this
    linarith
  refine ⟨a, b, ?_⟩
  set E' : Matrix κ κ ℤ := E - (vecMulVec a b - vecMulVec b a)
  have act : ∀ w : κ → ℝ, E'.map (↑) *ᵥ w = E.map (↑) *ᵥ w -
      ((((↑) ∘ b) ⬝ᵥ w) • ((↑) ∘ a) - (((↑) ∘ a) ⬝ᵥ w) • ((↑) ∘ b)) := fun w => by
    ext u
    simp only [E', mulVec, dotProduct, map_apply, Matrix.sub_apply, vecMulVec_apply, Pi.sub_apply,
      Pi.smul_apply,
      Function.comp_apply, smul_eq_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun v _ => by push_cast; ring
  let W := LinearMap.ker (E'.map ((↑) : ℤ → ℝ)).mulVecLin ⊓
    LinearMap.ker (dotProductBilin ℝ ℝ (((↑) : ℤ → ℝ) ∘ a))
  have l1 : LinearMap.ker (E.map ((↑) : ℤ → ℝ)).mulVecLin < W := by
    refine lt_of_le_of_ne (fun w hw => ?_) fun e => ?_
    · have hw : E.map ((↑) : ℤ → ℝ) *ᵥ w = 0 := hw
      have h1 : (((↑) : ℤ → ℝ) ∘ a) ⬝ᵥ w = 0 := mul_left_cancel₀ (Int.cast_ne_zero.2 d0) (by
        simpa [mulVec, dotProduct, ha, Finset.mul_sum, mul_assoc] using congrFun hw x)
      have h2 : (((↑) : ℤ → ℝ) ∘ b) ⬝ᵥ w = 0 := by
        have : ((↑) : ℤ → ℝ) ∘ b = ((↑) ∘ y) ᵥ* E.map (↑) := by
          ext v; simp [b, vecMul, dotProduct]
        rw [this, ← dotProduct_mulVec, hw, dotProduct_zero]
      exact ⟨by simp [act, hw, h1, h2], h1⟩
    · have : Pi.single x 1 ∈ W := ⟨funext fun u => by simp [act, w273546, w279451, al x u, ha], by simp [w273546]⟩
      have := congrFun (LinearMap.mem_ker.1 (e ▸ this)) z
      simp [al x z, hz] at this
  have w079641 : W < LinearMap.ker (E'.map ((↑) : ℤ → ℝ)).mulVecLin := by
    have c1 : (((↑) : ℤ → ℝ) ∘ a) ⬝ᵥ (↑) ∘ y = 1 := by
      simpa [dotProduct] using congrArg ((↑) : ℤ → ℝ) ay
    have c2 : (((↑) : ℤ → ℝ) ∘ b) ⬝ᵥ (↑) ∘ y = 0 := by
      simpa [dotProduct] using congrArg ((↑) : ℤ → ℝ) w312836
    have w915672 : E.map ((↑) : ℤ → ℝ) *ᵥ (↑) ∘ y = -(↑) ∘ b := funext fun u => by
      simpa [mulVec, dotProduct] using congrArg ((↑) : ℤ → ℝ) (congrFun hb u)
    refine lt_of_le_of_ne inf_le_left fun e => ?_
    have : (↑) ∘ y ∈ W := e ▸ LinearMap.mem_ker.2 (by simp [act, c1, c2, w915672])
    exact one_ne_zero (c1.symm.trans this.2)
  exact (Nat.succ_le_succ (Submodule.finrank_lt_finrank_of_lt l1)).trans
    (Submodule.finrank_lt_finrank_of_lt w079641)

private theorem w298476 (alt : Eᵀ = -E)
    (h : Fintype.card κ ≤ Module.finrank ℝ (LinearMap.ker (E.map ((↑) : ℤ → ℝ)).mulVecLin) + 2 *
      g) :
    ∃ A B : Matrix (Fin g) κ ℤ, ∀ u v, E u v = ∑ i, (A i u * B i v - B i u * A i v) := by
  induction g generalizing E with
  | zero =>
    have top := Submodule.eq_top_of_finrank_eq (S := LinearMap.ker (E.map ((↑) : ℤ → ℝ)).mulVecLin)
      (le_antisymm (Submodule.finrank_le _) (by simpa using h))
    refine ⟨0, 0, fun u v => ?_⟩
    have : E.map ((↑) : ℤ → ℝ) *ᵥ Pi.single v 1 = 0 := LinearMap.mem_ker.1 (top ▸ Submodule.mem_top)
    simpa using congrFun this u
  | succ g ih =>
    rcases eq_or_ne E 0 with rfl | h0
    · exact ⟨0, 0, by simp⟩
    obtain ⟨a, b, hab⟩ := w331119 alt h0
    obtain ⟨A, B, hAB⟩ := ih (E := E - (vecMulVec a b - vecMulVec b a))
      (by rw [transpose_sub, transpose_sub, transpose_vecMulVec, transpose_vecMulVec, alt]; abel)
        (by omega)
    refine ⟨vecCons a A, vecCons b B, fun u v => ?_⟩
    rw [Fin.sum_univ_succ]
    change _ = a u * b v - b u * a v + ∑ i, (A i u * B i v - B i u * A i v)
    simp only [← hAB, Matrix.sub_apply, vecMulVec_apply]
    ring

private theorem w224059 (alt : Eᵀ = -E) (h : Fintype.card κ ≤ 2 * g) :
    ∃ C : Matrix (Fin g ⊕ Fin g) κ ℤ, Cᵀ * -J (Fin g) ℤ * C = E := by
  obtain ⟨A, B, hAB⟩ := w298476 alt (h.trans (Nat.le_add_left _ _))
  refine ⟨fromRows A B, ?_⟩
  rw [transpose_fromRows, J, fromBlocks_neg, fromCols_mul_fromBlocks, fromCols_mul_fromRows]
  ext u v
  simp [hAB, mul_apply, sub_eq_neg_add, Finset.sum_add_distrib]

private theorem w763207 {α β γ : Type} [Fintype β] (A : Matrix α β ℝ) (B : Matrix β γ ℝ) :
    (A * B).map ((↑) : ℝ → ℂ) = A.map Complex.ofReal * B.map Complex.ofReal :=
      Matrix.map_mul (f := Complex.ofRealHom)

omit [DecidableEq κ] in
private theorem w133949 {A D : Matrix κ κ ℝ} (hA : A.PosDef) (hD : D.PosDef) :
    (fromBlocks A 0 0 D).PosDef := by
  refine .of_dotProduct_mulVec_pos (hA.1.fromBlocks (by simp) hD.1) fun x hx => ?_
  have h1 := hA.posSemidef.dotProduct_mulVec_nonneg (x ∘ Sum.inl)
  have h2 := hD.posSemidef.dotProduct_mulVec_nonneg (x ∘ Sum.inr)
  have e : star x ⬝ᵥ fromBlocks A 0 0 D *ᵥ x =
      star (x ∘ Sum.inl) ⬝ᵥ A *ᵥ (x ∘ Sum.inl) + star (x ∘ Sum.inr) ⬝ᵥ D *ᵥ (x ∘ Sum.inr) := by
    simp [fromBlocks_mulVec, dotProduct, Fintype.sum_sum_type]
  rw [e]
  by_cases h : x ∘ Sum.inl = 0
  · refine add_pos_of_nonneg_of_pos h1 (hD.dotProduct_mulVec_pos fun h' => hx (funext ?_))
    rintro (i | i)
    exacts [congrFun h i, congrFun h' i]
  · exact add_pos_of_pos_of_nonneg (hA.dotProduct_mulVec_pos h) h2

private noncomputable def w703084 (P : Matrix (Fin g) κ ℂ) : (κ → ℝ) →ₗ[ℝ] (Fin g → ℂ) :=
  P.mulVecLin.restrictScalars ℝ ∘ₗ Complex.ofRealCLM.toLinearMap.compLeft κ

private theorem w836993.w316155 {P : Matrix (Fin g) κ ℂ} (h : w836993 P j) : j * j = -1 := by
  have e : P * (j * j).map Complex.ofReal = P * (-1 : Matrix κ κ ℝ).map Complex.ofReal := by
    rw [w763207, ← Matrix.mul_assoc, h.1, Matrix.smul_mul, h.1, smul_smul, Complex.I_mul_I,
      Matrix.map_neg _ Complex.ofReal_neg, Matrix.map_one _ Complex.ofReal_zero Complex.ofReal_one]
    simp
  ext u v
  exact congrFun (h.2.1 (a₁ := fun u => (j * j) u v) (a₂ := fun u => (-1 : Matrix κ κ ℝ) u v)
    (funext fun i => congrFun₂ e i v)) u

private theorem w323507 {P : Matrix (Fin g) (Fin g ⊕ Fin g) ℂ} {j : Matrix _ _ ℝ}
    (h : P * j.map Complex.ofReal = Complex.I • P) (sq : j * j = -1)
      (pos : (jᵀ * -J (Fin g) ℝ).PosDef) :
    ∃ Ω N : Matrix (Fin g) (Fin g) ℂ, w021954 Ω ∧ N * w382696 Ω = P := by
  obtain ⟨A, B, C, D, rfl⟩ : ∃ A B C D, j = fromBlocks A B C D :=
    ⟨_, _, _, _, j.fromBlocks_toBlocks.symm⟩
  obtain ⟨M, N, rfl⟩ : ∃ M N, P = fromCols M N := ⟨_, _, P.fromCols_toCols.symm⟩
  rw [fromBlocks_transpose, J, fromBlocks_neg, fromBlocks_multiply] at pos
  have hB : B.PosDef := by
    have := (pos.submatrix Sum.inr_injective).transpose
    convert this using 1
    ext a b; simp
  have hD : D = -Aᵀ := by
    ext a b
    have := congrFun₂ pos.1 (.inl a) (.inr b)
    simp at this ⊢
    linarith
  have hBs : Bᵀ = B := hB.1
  have u : IsUnit B.det := (isUnit_iff_isUnit_det _).1 hB.isUnit
  rw [fromBlocks_multiply] at sq
  have hAB : A * B + B * D = 0 := by
    ext a b
    simpa using congrFun₂ sq (.inl a) (.inr b)
  have sym : (D * B⁻¹)ᵀ = D * B⁻¹ := by
    rw [transpose_mul, transpose_nonsing_inv, hBs, hD, transpose_neg, transpose_transpose]
    rw [hD, Matrix.mul_neg, add_neg_eq_zero] at hAB
    calc B⁻¹ * -A = -(B⁻¹ * (A * B) * B⁻¹) := by
          rw [Matrix.mul_neg, Matrix.mul_assoc, mul_nonsing_inv_cancel_right _ _ u]
      _ = _ := by rw [hAB, nonsing_inv_mul_cancel_left _ _ u, Matrix.neg_mul]
  rw [fromBlocks_map, fromCols_mul_fromBlocks] at h
  have h2 : M * B.map Complex.ofReal + N * D.map Complex.ofReal = Complex.I • N := by
    ext a b
    simpa using congrFun₂ h a (.inr b)
  refine ⟨Complex.I • (B⁻¹).map Complex.ofReal - (D * B⁻¹).map Complex.ofReal, N, ⟨?_, ?_⟩, ?_⟩
  · rw [IsSymm, transpose_sub, transpose_smul, ← transpose_map, ← transpose_map, sym,
      transpose_nonsing_inv, hBs]
  · convert hB.inv using 1
    ext a b; simp
  · rw [mul_fromCols, Matrix.mul_one, Matrix.mul_sub, Matrix.mul_smul, ← Matrix.smul_mul, ← h2,
      Matrix.add_mul,
      w763207, Matrix.mul_assoc M, ← w763207 B, mul_nonsing_inv _ u,
      Matrix.map_one _ Complex.ofReal_zero Complex.ofReal_one, Matrix.mul_one, Matrix.mul_assoc,
        add_sub_cancel_right]

theorem w974556 {Ω : Matrix (Fin g) (Fin g) ℂ} (h : w021954 Ω) :
    ∃ j, w836993 (w382696 Ω) j ∧ v431334 j (-J (Fin g) ℤ) := by
  obtain ⟨X, Y, rfl⟩ :
    ∃ X Y : Matrix (Fin g) (Fin g) ℝ, Ω = X.map Complex.ofReal + Complex.I • Y.map Complex.ofReal :=
    ⟨Ω.map Complex.re, Ω.map Complex.im, by ext a b; simp [mul_comm Complex.I]⟩
  have hY : Y.PosDef := by
    convert h.2 using 1
    ext a b; simp
  have hX : Xᵀ = X := by
    ext a b
    simpa using congrArg Complex.re (congrFun₂ h.1 a b)
  have w502759 : Yᵀ = Y := hY.1
  have u : IsUnit Y.det := (isUnit_iff_isUnit_det _).1 hY.isUnit
  have one : (1 : Matrix (Fin g) (Fin g) ℝ).map ((↑) : ℝ → ℂ) = 1 :=
    Matrix.map_one _ Complex.ofReal_zero Complex.ofReal_one
  have c : Y.map ((↑) : ℝ → ℂ) * (Y⁻¹).map Complex.ofReal = 1 := by
    rw [← w763207, mul_nonsing_inv _ u, one]
  have w443008 : w836993 (w382696 (X.map Complex.ofReal + Complex.I • Y.map Complex.ofReal))
      (fromBlocks (Y⁻¹ * X) Y⁻¹ (-(Y + X * Y⁻¹ * X)) (-(X * Y⁻¹))) := by
    constructor
    · rw [fromBlocks_map, fromCols_mul_fromBlocks]
      simp only [Matrix.map_neg _ Complex.ofReal_neg, Matrix.map_add _ Complex.ofReal_add,
        w763207,
        Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul, ← Matrix.mul_assoc, c]
      ext a (b | b)
      · simp [mul_add, ← mul_assoc]
        ring
      · simp
    · obtain ⟨L, hL⟩ := h.w643088
      convert L.bijective.comp (Equiv.sumArrowEquivProdArrow _ _ ℝ).bijective using 1
      ext x a
      simp [hL, w635763, w903786, mulVec, dotProduct, Fintype.sum_sum_type, one_apply,
        Equiv.sumArrowEquivProdArrow]
  refine ⟨_, w443008, w443008.w316155, by rw [transpose_neg, J_transpose], ?_, ?_⟩
  · have := (w133949 hY hY.inv).conjTranspose_mul_mul_same (B := fromBlocks 1 0 X 1)
      (mulVec_injective_of_isUnit (by simp [isUnit_iff_isUnit_det]))
    convert this using 1
    rw [Matrix.map_neg _ Int.cast_neg, show (J (Fin g) ℤ).map ((↑) : ℤ → ℝ) = J (Fin g) ℝ from
      map_J _ (Int.castRingHom ℝ), J, fromBlocks_neg, fromBlocks_transpose,
        conjTranspose_eq_transpose_of_trivial,
      fromBlocks_transpose]
    simp [fromBlocks_multiply, transpose_nonsing_inv, hX, w502759, Matrix.mul_assoc]
  · rw [det_neg]
    exact (isUnit_one.neg.pow _).mul (isUnit_det_J _ _)

theorem w756920 {P : Matrix (Fin g) κ ℂ} (h : w836993 P j) (alt : Eᵀ = -E)
    (pos : (jᵀ * E.map ((↑) : ℤ → ℝ)).PosDef) :
    ∃ (Ω N : Matrix (Fin g) (Fin g) ℂ) (C : Matrix (Fin g ⊕ Fin g) κ ℤ), w021954 Ω ∧
      N.det ≠ 0 ∧
      N * (w382696 Ω * C.map ((↑) : ℤ → ℂ)) = P ∧ Cᵀ * -J (Fin g) ℤ * C = E := by
  have card : Fintype.card κ = 2 * g := by
    simpa [Module.finrank_pi_fintype,
      mul_comm] using (LinearEquiv.ofBijective (w703084 P) h.2).finrank_eq
  obtain ⟨C, hC⟩ := w224059 alt card.le
  have hC' : (C.map ((↑) : ℤ → ℝ))ᵀ * -J (Fin g) ℝ * C.map ((↑) : ℤ → ℝ) = E.map ((↑) : ℤ → ℝ) := by
    rw [← hC, ← map_J _ (Int.castRingHom ℝ)]
    ext u v
    simp only [mul_apply, map_apply, transpose_apply, Matrix.neg_apply, Int.cast_sum, Int.cast_mul,
      Int.cast_neg,
      eq_intCast]
  have u : IsUnit (E.map ((↑) : ℤ → ℝ)).det := by
    have := (isUnit_iff_isUnit_det _).1 pos.isUnit
    rw [det_mul] at this
    exact isUnit_of_mul_isUnit_right this
  obtain ⟨C', l⟩ : ∃ C' : Matrix κ (Fin g ⊕ Fin g) ℝ, C' * C.map ((↑) : ℤ → ℝ) = 1 :=
    ⟨(E.map ((↑) : ℤ → ℝ))⁻¹ * ((C.map ((↑) : ℤ → ℝ))ᵀ * -J (Fin g) ℝ), by
      rw [Matrix.mul_assoc, hC', nonsing_inv_mul _ u]⟩
  have r : C.map ((↑) : ℤ → ℝ) * C' = 1 :=
    (mul_eq_one_comm_of_card_eq _ _ _ (by simp [card, two_mul])).1 l
  have one : (1 : Matrix κ κ ℝ).map ((↑) : ℝ → ℂ) = 1 :=
    Matrix.map_one _ Complex.ofReal_zero Complex.ofReal_one
  obtain ⟨Ω, N, w976298, hN⟩ :=
    w323507 (P := P * C'.map Complex.ofReal) (j := C.map ((↑) : ℤ → ℝ) * j * C')
    (by rw [Matrix.mul_assoc, ← w763207, ← Matrix.mul_assoc, ← Matrix.mul_assoc, l,
      Matrix.one_mul,
      w763207, ← Matrix.mul_assoc, h.1, Matrix.smul_mul])
    (by rw [Matrix.mul_assoc _ C', ← Matrix.mul_assoc C', ← Matrix.mul_assoc C', l, Matrix.one_mul,
      Matrix.mul_assoc,
      ← Matrix.mul_assoc j, h.w316155, Matrix.neg_mul, Matrix.one_mul, Matrix.mul_neg, r])
    (by
      have := pos.conjTranspose_mul_mul_same (B := C') (Function.LeftInverse.injective
        (g := (C.map ((↑) : ℤ → ℝ)).mulVec) fun x => by rw [mulVec_mulVec, r, one_mulVec])
      convert this using 1
      simp only [← hC', conjTranspose_eq_transpose_of_trivial, transpose_mul, Matrix.mul_assoc, r,
        Matrix.mul_one])
  have e : N * (w382696 Ω * C.map ((↑) : ℤ → ℂ)) = P := by
    rw [← Matrix.mul_assoc, hN, show C.map ((↑) : ℤ → ℂ) = (C.map ((↑) : ℤ →
      ℝ)).map Complex.ofReal by ext; simp,
      Matrix.mul_assoc, ← w763207, l, one, Matrix.mul_one]
  refine ⟨Ω, N, C, w976298, ((isUnit_iff_isUnit_det _).1 (mulVec_surjective_iff_isUnit.1 fun w =>
    ?_)).ne_zero, e, hC⟩
  obtain ⟨x, hx⟩ := h.2.2 w
  exact ⟨(w382696 Ω * C.map ((↑) : ℤ → ℂ)) *ᵥ fun i => (x i : ℂ), by
    rw [mulVec_mulVec, e]; exact hx⟩

end w595962

end

namespace w595962

open Matrix

variable {κ : Type} [Fintype κ] [DecidableEq κ] {j : Matrix κ κ ℝ} {E e : Matrix κ κ ℤ}
    {N t k g : ℕ}

theorem w022179 (he : e * e = e) :
    ∃ (r : ℕ) (A : Matrix (Fin r) κ ℤ) (B : Matrix κ (Fin r) ℤ), B * A = e ∧ A * B = 1 := by
  obtain ⟨r, b⟩ := Submodule.basisOfPid (Pi.basisFun ℤ κ) (LinearMap.range e.mulVecLin)
  let a : (κ → ℤ) →ₗ[ℤ] (Fin r → ℤ) := b.equivFun.toLinearMap ∘ₗ e.mulVecLin.rangeRestrict
  let c : (Fin r → ℤ) →ₗ[ℤ] (κ → ℤ) :=
    (LinearMap.range e.mulVecLin).subtype ∘ₗ b.equivFun.symm.toLinearMap
  refine ⟨r, LinearMap.toMatrix' a, LinearMap.toMatrix' c, ?_, ?_⟩
  · rw [← LinearMap.toMatrix'_comp]
    have : c ∘ₗ a = Matrix.toLin' e := by
      refine LinearMap.ext fun x => ?_
      simp [a, c, Matrix.toLin'_apply]
    rw [this, LinearMap.toMatrix'_toLin']
  · rw [← LinearMap.toMatrix'_comp, ← LinearMap.toMatrix'_id]
    congr 1
    refine LinearMap.ext fun x => ?_
    have : e.mulVecLin.rangeRestrict (c x) = b.equivFun.symm x := by
      obtain ⟨y, hy⟩ := (b.equivFun.symm x).2
      refine Subtype.ext ?_
      change e *ᵥ (b.equivFun.symm x).1 = _
      rw [← hy, mulVecLin_apply, mulVec_mulVec, he]
    change b.equivFun (e.mulVecLin.rangeRestrict (c x)) = x
    rw [this, LinearEquiv.apply_symm_apply]

theorem w030019 {Ω : Matrix (Fin g) (Fin g) ℂ} {z : Fin g → ℂ} :
    z ∈ v610481 Ω ↔ ∃ m : Fin g ⊕ Fin g → ℤ, w382696 Ω *ᵥ (fun i => (m i : ℂ)) = z := Iff.rfl

omit [DecidableEq κ] in
theorem w836993.v193183 {P : Matrix (Fin g) κ ℂ} (p : w836993 P j) {ι : Type} {X Y : Matrix κ ι ℝ}
    (h : P * X.map ((↑) : ℝ → ℂ) = P * Y.map ((↑) : ℝ → ℂ)) : X = Y := by
  ext a b
  refine congrFun (p.2.1 (a₁ := fun i => X i b) (a₂ := fun i => Y i b) ?_) a
  funext c
  exact congrFun (congrFun h c) b

theorem w836993.v806608 {P : Matrix (Fin g) κ ℂ} (p : w836993 P j) : j * j = -1 := by
  refine p.v193183 ?_
  have h1 : (j * j).map ((↑) : ℝ → ℂ) = j.map ((↑) : ℝ → ℂ) * j.map ((↑) : ℝ → ℂ) :=
    Matrix.map_mul (f := Complex.ofRealHom)
  have h2 : (-1 : Matrix κ κ ℝ).map ((↑) : ℝ → ℂ) = -1 := by
    ext a b
    by_cases h : a = b <;> simp [h]
  rw [h1, h2, ← Matrix.mul_assoc, p.1, Matrix.smul_mul, p.1, smul_smul]
  simp

theorem w235788 {Λ : AddSubgroup (Fin g → ℂ)} (c : (Λ : Set (Fin g → ℂ)).Countable)
    {T : Matrix (Fin g) (Fin g) ℂ} (h : ∀ z, T *ᵥ z - z ∈ Λ) : T = 1 := by
  refine Matrix.ext_iff_mulVec.2 fun z => ?_
  by_contra hz
  rw [one_mulVec, ← sub_eq_zero] at hz
  have inj : Function.Injective fun s : ℂ => s • (T *ᵥ z - z) := smul_left_injective ℂ hz
  have : (Set.univ : Set ℂ).Countable := by
    refine (c.preimage_of_injOn (f := fun s : ℂ => s • (T *ᵥ z - z)) inj.injOn).mono fun s _ => ?_
    have := h (s • z)
    rwa [mulVec_smul, ← smul_sub] at this
  exact not_countable_complex this

theorem w990474 {h : ℕ} {Λ : AddSubgroup (Fin g → ℂ)} (c : (Λ : Set (Fin g →
    ℂ)).Countable)
    {M : Matrix (Fin h) (Fin g) ℂ} {Q : Matrix (Fin g) (Fin h) ℂ} (H : ∀ z, Q *ᵥ M *ᵥ z - z ∈ Λ) :
      Q * M = 1 :=
  w235788 c fun z => mulVec_mulVec z Q M ▸ H z

section w792449
variable {α β γ : Type} [Fintype β]

theorem w357599 (R : Type) [Ring R] (X : Matrix α β ℤ) (Y : Matrix β γ ℤ) :
    (X * Y).map ((↑) : ℤ → R) = X.map ((↑) : ℤ → R) * Y.map ((↑) : ℤ → R) :=
  Matrix.map_mul (f := Int.castRingHom R)

theorem w132942 (X : Matrix α β ℝ) (Y : Matrix β γ ℝ) :
    (X * Y).map ((↑) : ℝ → ℂ) = X.map ((↑) : ℝ → ℂ) * Y.map ((↑) : ℝ → ℂ) :=
  Matrix.map_mul (f := Complex.ofRealHom)

omit [Fintype β] in
theorem w715680 (X : Matrix α β ℤ) :
    (X.map ((↑) : ℤ → ℝ)).map ((↑) : ℝ → ℂ) = X.map (↑) := by
  ext; simp

private theorem w600240 (X : Matrix α β ℤ) (x : β → ℝ) :
    X.map ((↑) : ℤ → ℂ) *ᵥ (fun i => (x i : ℂ)) = fun i => ((X.map ((↑) : ℤ → ℝ) *ᵥ x) i : ℂ) := by
  ext; simp [mulVec, dotProduct]

theorem w735170 (R : Type) [Ring R] (X : Matrix α β ℤ) (x : β → ℤ) :
    X.map ((↑) : ℤ → R) *ᵥ ((↑) ∘ x) = (↑) ∘ (X *ᵥ x) := by
  ext; simp [mulVec, dotProduct]

end w792449

theorem w836993.w306530 {P : Matrix (Fin g) κ ℂ} {Λ : AddSubgroup (Fin g →
    ℂ)} (p : w836993 P j)
    (alt : Eᵀ = -E) (pos : (jᵀ * E.map ((↑) : ℤ → ℝ)).PosDef) (w502884 : ∀ z, z ∈ Λ ↔ ∃ m : κ → ℤ,
      P *ᵥ ((↑) ∘ m) = z)
    (ker : ∀ (x : κ → ℝ) (y : κ → ℤ), E.map (↑) *ᵥ x = (↑) ∘ y → ∃ z : κ → ℤ, k • x = (↑) ∘ z) :
    w705118 Λ k := by
  obtain ⟨Ω, M, C, w976298, hM, hP, hE⟩ := w756920 p alt pos
  have inj : Function.Injective M.mulVec := mulVec_injective_iff_isUnit.2
    ((isUnit_iff_isUnit_det M).2 (isUnit_iff_ne_zero.2 hM))
  refine ⟨Ω, M, w976298, hM, fun z hz => ?_, fun z hz => ?_⟩
  · obtain ⟨m, hm⟩ := (w502884 _).1 hz
    rw [← hP, ← mulVec_mulVec, ← mulVec_mulVec, w735170] at hm
    exact ⟨C *ᵥ m, inj hm⟩
  · obtain ⟨m, rfl⟩ := w030019.1 hz
    obtain ⟨x, hx⟩ := p.2.2 (M *ᵥ w382696 Ω *ᵥ fun i => (m i : ℂ))
    obtain ⟨j', p', -⟩ := w974556 w976298
    have hx' : P *ᵥ (fun i => (x i : ℂ)) = M *ᵥ w382696 Ω *ᵥ fun i => (m i : ℂ) := hx
    have hC : C.map ((↑) : ℤ → ℝ) *ᵥ x = (↑) ∘ m := by
      rw [← hP, ← mulVec_mulVec, ← mulVec_mulVec, w600240] at hx'
      refine p'.2.1 ?_
      simpa using inj hx'
    obtain ⟨w, hw⟩ := ker x ((Cᵀ * -J (Fin g) ℤ) *ᵥ m) (by
      rw [← hE, w357599, ← mulVec_mulVec x, hC, w735170])
    refine (w502884 _).2 ⟨w, ?_⟩
    rw [← hx', ← mulVec_smul]
    congr 1
    funext i
    have := congrFun hw i
    simp only [Pi.smul_apply, nsmul_eq_mul, Function.comp_apply] at this ⊢
    exact_mod_cast this.symm

theorem w836993.w030040 {Ω T : Matrix (Fin g) (Fin g) ℂ} {j}
    (p : w836993 (w382696 Ω) j)
    (hT : ∀ z ∈ v610481 Ω, T *ᵥ z ∈ v610481 Ω) :
    ∃ e ∈ w731685 j, w382696 Ω * e.map ((↑) : ℤ → ℂ) = T * w382696 Ω := by
  choose m hm using fun a => w030019.1 (hT _ (w030019.2 ⟨Pi.single a 1, rfl⟩))
  have he : w382696 Ω * (Matrix.of fun a b => m b a).map ((↑) : ℤ →
    ℂ) = T * w382696 Ω := by
    ext a b
    have := congrFun (hm b) a
    rw [mulVec_mulVec] at this
    simpa [mulVec, dotProduct, Pi.single_apply, Matrix.mul_apply] using this
  generalize (Matrix.of fun a b => m b a) = e at he
  refine ⟨e, Subring.mem_comap.2 (Subring.mem_centralizer_iff.2 fun x hx => ?_), he⟩
  obtain rfl : j = x := hx.symm
  change j * e.map ((↑) : ℤ → ℝ) = e.map ((↑) : ℤ → ℝ) * j
  refine p.v193183 ?_
  rw [w132942, w132942, w715680, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    he, p.1,
    Matrix.smul_mul, he, Matrix.mul_assoc, p.1, Matrix.mul_smul]

theorem w008825 (sq : j * j = -1) (k₀ : k ≠ 0) (w059609 : (jᵀ * E.map ((↑) : ℤ →
    ℝ)).PosSemidef)
    (ker : ∀ (x : κ → ℝ) (y : κ → ℤ), E.map (↑) *ᵥ x = (↑) ∘ y → ∃ z : κ → ℤ, k • x = (↑) ∘ z) :
    (jᵀ * E.map ((↑) : ℤ → ℝ)).PosDef := by
  refine w059609.posDef_iff_isUnit.2 (IsUnit.mul ?_ (mulVec_injective_iff_isUnit.1 ?_))
  · rw [isUnit_transpose]
    exact isUnit_of_mul_isUnit_left (sq ▸ isUnit_one.neg)
  · refine (injective_iff_map_eq_zero (E.map ((↑) : ℤ → ℝ)).mulVecLin).2 fun x hx => ?_
    funext i
    by_contra hi
    have hi' : x i ≠ 0 := hi
    have k' : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 k₀
    obtain ⟨z, hz⟩ := ker ((2 * k * x i)⁻¹ • x) 0 (by
      rw [mulVec_smul, ← mulVecLin_apply, hx]; ext; simp)
    have h := congrFun hz i
    simp only [Pi.smul_apply, nsmul_eq_mul, smul_eq_mul, Function.comp_apply] at h
    have : (1 : ℝ) = 2 * z i := by rw [← h]; field_simp
    have : (1 : ℤ) = 2 * z i := by exact_mod_cast this
    omega

theorem w532867 {h : ℕ} {Λ : AddSubgroup (Fin g →
    ℂ)} {Ω : Matrix (Fin h) (Fin h) ℂ}
    {M : Matrix (Fin h) (Fin g) ℂ} {Q : Matrix (Fin g) (Fin h) ℂ} (w762839 : Q * M = 1)
    (hQ : ∀ z ∈ v610481 Ω, Q *ᵥ z ∈ Λ) (hM : ∀ z, z ∈ Λ ↔ M *ᵥ z ∈ v610481 Ω) {j}
    (p : w836993 (w382696 Ω) j) (k₀ : k ≠ 0)
    (all : ∀ e ∈ w731685 j, e * e = e → w350330 j e k) : w705118 Λ k := by
  obtain ⟨e, w221971, he⟩ := p.w030040 (T := M * Q) fun z hz => by
    rw [← mulVec_mulVec]; exact (hM _).1 (hQ z hz)
  set P := w382696 Ω with hP
  have w955793 : Q * P * e.map ((↑) : ℤ → ℂ) = Q * P := by
    rw [Matrix.mul_assoc, he, ← Matrix.mul_assoc, ← Matrix.mul_assoc, w762839, Matrix.one_mul]
  have idem : e * e = e := by
    refine Matrix.map_injective (Int.cast_injective (α := ℝ)) (p.v193183 ?_)
    change _ * Matrix.map (Matrix.map _ _) _ = _ * Matrix.map (Matrix.map _ _) _
    rw [w715680, w715680, w357599, ← Matrix.mul_assoc, he,
      Matrix.mul_assoc M,
      Matrix.mul_assoc M, w955793]
  obtain ⟨G, alt, w961495, w059609, ker⟩ := all e w221971 idem
  obtain ⟨r, A, B, w418024, AB⟩ := w022179 idem
  have eB : e * B = B := by rw [← w418024, Matrix.mul_assoc, AB, Matrix.mul_one]
  have w659517 : eᵀ * G = G := by
    have := congrArg transpose w961495
    rwa [transpose_mul, alt, Matrix.mul_neg, neg_inj] at this
  have w915428 : ∀ x : Fin r → ℝ, A.map ((↑) : ℤ → ℝ) *ᵥ B.map ((↑) : ℤ → ℝ) *ᵥ x = x := fun x => by
    rw [mulVec_mulVec, ← w357599, AB, Matrix.map_one _ Int.cast_zero Int.cast_one,
      one_mulVec]
  have w769884 : ∀ x : Fin r → ℝ, e.map ((↑) : ℤ → ℝ) *ᵥ B.map ((↑) : ℤ → ℝ) *ᵥ x = B.map ((↑) : ℤ →
    ℝ) *ᵥ x :=
    fun x => by rw [mulVec_mulVec, ← w357599, eB]
  have w736521 : ∀ (x : Fin r → ℝ) (y : _ → ℤ), G.map (↑) *ᵥ B.map (↑) *ᵥ x = ((↑) : ℤ → ℝ) ∘ y →
      ∃ z : Fin r → ℤ, k • x = (↑) ∘ z := fun x y hy => by
    obtain ⟨z, hz⟩ := ker _ y hy
    refine ⟨A *ᵥ z, ?_⟩
    rw [← w735170, ← hz, w769884, mulVec_smul, w915428]
  have w443008 : w836993 (Q * P * B.map ((↑) : ℤ → ℂ)) (A.map ((↑) : ℤ → ℝ) * j * B.map ((↑) : ℤ →
    ℝ)) := by
    refine ⟨?_, fun x y hxy => ?_, fun z => ?_⟩
    · rw [w132942, w132942, w715680, w715680,
        ← Matrix.mul_assoc,
        ← Matrix.mul_assoc, Matrix.mul_assoc (Q * P), ← w357599, w418024, w955793, Matrix.mul_assoc Q,
          p.1,
        Matrix.mul_smul, Matrix.smul_mul]
    · have key : ∀ x : Fin r → ℝ, M *ᵥ (Q * P * B.map ((↑) : ℤ → ℂ)) *ᵥ (fun i => (x i : ℂ)) =
          P *ᵥ fun i => ((B.map ((↑) : ℤ → ℝ) *ᵥ x) i : ℂ) := fun x => by
        rw [mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← he, Matrix.mul_assoc,
          ← w357599, eB,
          ← mulVec_mulVec, w600240]
      have := congrArg (M *ᵥ ·) hxy
      simp only [key] at this
      rw [← w915428 x, ← w915428 y, p.2.1 this]
    · obtain ⟨y, hy⟩ := p.2.2 (M *ᵥ z)
      refine ⟨A.map ((↑) : ℤ → ℝ) *ᵥ y, ?_⟩
      have hy' : P *ᵥ (fun i => (y i : ℂ)) = M *ᵥ z := hy
      change _ *ᵥ (fun i => ((A.map ((↑) : ℤ → ℝ) *ᵥ y) i : ℂ)) = z
      rw [← w600240, mulVec_mulVec, Matrix.mul_assoc (Q * P), ← w357599,
        w418024, w955793,
        ← mulVec_mulVec, hy', mulVec_mulVec, w762839, one_mulVec]
  have AE : Aᵀ * (Bᵀ * G * B) = G * B := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← transpose_mul, w418024, w659517]
  have w638935 : ∀ (x : Fin r → ℝ) (y : Fin r → ℤ), (Bᵀ * G * B).map (↑) *ᵥ x = ((↑) : ℤ → ℝ) ∘ y →
      ∃ z : Fin r → ℤ, k • x = (↑) ∘ z := fun x y hy => w736521 x (Aᵀ *ᵥ y) (by
    rw [mulVec_mulVec, ← w357599, ← AE, w357599, ← mulVec_mulVec x, hy,
      w735170])
  refine w443008.w306530 (E := Bᵀ * G * B) ?_ (w008825 w443008.v806608 k₀ ?_ w638935)
    (fun z => ?_) w638935
  · rw [transpose_mul, transpose_mul, transpose_transpose, alt, Matrix.neg_mul, Matrix.mul_neg,
      Matrix.mul_assoc]
  · have := w059609.conjTranspose_mul_mul_same (B.map ((↑) : ℤ → ℝ))
    rw [conjTranspose_eq_transpose_of_trivial] at this
    rwa [transpose_mul, transpose_mul, Matrix.mul_assoc, Matrix.mul_assoc, ← transpose_map (M := A),
      ← w357599, AE,
      w357599, ← Matrix.mul_assoc jᵀ, ← Matrix.mul_assoc]
  · constructor
    · intro hz
      obtain ⟨m, hm⟩ := w030019.1 ((hM z).1 hz)
      refine ⟨A *ᵥ m, ?_⟩
      rw [← w735170, mulVec_mulVec, Matrix.mul_assoc (Q * P), ← w357599,
        w418024, w955793,
        ← mulVec_mulVec]
      exact (congrArg (Q *ᵥ ·) hm).trans (by simp only [mulVec_mulVec, w762839, one_mulVec])
    · rintro ⟨m, rfl⟩
      rw [← mulVec_mulVec, ← mulVec_mulVec, w735170]
      exact hQ _ (w030019.2 ⟨_, rfl⟩)

theorem w957564.w306530 {h : ℕ} {Λ : AddSubgroup (Fin g →
    ℂ)} {Ω : Matrix (Fin h) (Fin h) ℂ}
    (f : w957564 Λ Ω) {j} (p : w836993 (w382696 Ω) j) (k₀ : k ≠ 0)
    (all : ∀ e ∈ w731685 j, e * e = e → w350330 j e k) : w705118 Λ k := by
  obtain ⟨-, M, Q, w762839, hQ, hM⟩ := f
  exact w532867 w762839 hQ hM p k₀ all

end w595962
