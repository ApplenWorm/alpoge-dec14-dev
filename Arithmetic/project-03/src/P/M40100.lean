import P.M65233

namespace w595962

open Matrix

variable {κ : Type} [Fintype κ] [DecidableEq κ] {j : Matrix κ κ ℝ} {E e : Matrix κ κ ℤ} {N t k g : ℕ}

private theorem w331119 (alt : Eᵀ = -E) (h0 : E ≠ 0) : ∃ a b : κ → ℤ,
    Module.finrank ℝ (LinearMap.ker (E.map ((↑) : ℤ → ℝ)).mulVecLin) + 2 ≤
      Module.finrank ℝ (LinearMap.ker ((E - (vecMulVec a b - vecMulVec b a)).map ((↑) : ℤ → ℝ)).mulVecLin) := by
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
    simp only [E', mulVec, dotProduct, map_apply, Matrix.sub_apply, vecMulVec_apply, Pi.sub_apply, Pi.smul_apply,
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
    have c1 : (((↑) : ℤ → ℝ) ∘ a) ⬝ᵥ (↑) ∘ y = 1 := by simpa [dotProduct] using congrArg ((↑) : ℤ → ℝ) ay
    have c2 : (((↑) : ℤ → ℝ) ∘ b) ⬝ᵥ (↑) ∘ y = 0 := by simpa [dotProduct] using congrArg ((↑) : ℤ → ℝ) w312836
    have w915672 : E.map ((↑) : ℤ → ℝ) *ᵥ (↑) ∘ y = -(↑) ∘ b := funext fun u => by
      simpa [mulVec, dotProduct] using congrArg ((↑) : ℤ → ℝ) (congrFun hb u)
    refine lt_of_le_of_ne inf_le_left fun e => ?_
    have : (↑) ∘ y ∈ W := e ▸ LinearMap.mem_ker.2 (by simp [act, c1, c2, w915672])
    exact one_ne_zero (c1.symm.trans this.2)
  exact (Nat.succ_le_succ (Submodule.finrank_lt_finrank_of_lt l1)).trans (Submodule.finrank_lt_finrank_of_lt w079641)

private theorem w298476 (alt : Eᵀ = -E)
    (h : Fintype.card κ ≤ Module.finrank ℝ (LinearMap.ker (E.map ((↑) : ℤ → ℝ)).mulVecLin) + 2 * g) :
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
      (by rw [transpose_sub, transpose_sub, transpose_vecMulVec, transpose_vecMulVec, alt]; abel) (by omega)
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

private theorem w132942 {α β γ : Type} [Fintype β] (A : Matrix α β ℝ) (B : Matrix β γ ℝ) :
    (A * B).map ((↑) : ℝ → ℂ) = A.map Complex.ofReal * B.map Complex.ofReal := Matrix.map_mul (f := Complex.ofRealHom)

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

private noncomputable def w263432 (P : Matrix (Fin g) κ ℂ) : (κ → ℝ) →ₗ[ℝ] (Fin g → ℂ) :=
  P.mulVecLin.restrictScalars ℝ ∘ₗ Complex.ofRealCLM.toLinearMap.compLeft κ

private theorem w836993.v806608 {P : Matrix (Fin g) κ ℂ} (h : w836993 P j) : j * j = -1 := by
  have e : P * (j * j).map Complex.ofReal = P * (-1 : Matrix κ κ ℝ).map Complex.ofReal := by
    rw [w132942, ← Matrix.mul_assoc, h.1, Matrix.smul_mul, h.1, smul_smul, Complex.I_mul_I,
      Matrix.map_neg _ Complex.ofReal_neg, Matrix.map_one _ Complex.ofReal_zero Complex.ofReal_one]
    simp
  ext u v
  exact congrFun (h.2.1 (a₁ := fun u => (j * j) u v) (a₂ := fun u => (-1 : Matrix κ κ ℝ) u v)
    (funext fun i => congrFun₂ e i v)) u

private theorem w323507 {P : Matrix (Fin g) (Fin g ⊕ Fin g) ℂ} {j : Matrix _ _ ℝ}
    (h : P * j.map Complex.ofReal = Complex.I • P) (sq : j * j = -1) (pos : (jᵀ * -J (Fin g) ℝ).PosDef) :
    ∃ Ω N : Matrix (Fin g) (Fin g) ℂ, w242173.K.w421579 Ω ∧ N * w382696 Ω = P := by
  obtain ⟨A, B, C, D, rfl⟩ : ∃ A B C D, j = fromBlocks A B C D := ⟨_, _, _, _, j.fromBlocks_toBlocks.symm⟩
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
  · rw [IsSymm, transpose_sub, transpose_smul, ← transpose_map, ← transpose_map, sym, transpose_nonsing_inv, hBs]
  · convert hB.inv using 1
    ext a b; simp
  · rw [mul_fromCols, Matrix.mul_one, Matrix.mul_sub, Matrix.mul_smul, ← Matrix.smul_mul, ← h2, Matrix.add_mul,
      w132942, Matrix.mul_assoc M, ← w132942 B, mul_nonsing_inv _ u,
      Matrix.map_one _ Complex.ofReal_zero Complex.ofReal_one, Matrix.mul_one, Matrix.mul_assoc, add_sub_cancel_right]

theorem w974556 {Ω : Matrix (Fin g) (Fin g) ℂ} (h : w242173.K.w421579 Ω) :
    ∃ j, w836993 (w382696 Ω) j ∧ v431334 j (-J (Fin g) ℤ) := by
  obtain ⟨X, Y, rfl⟩ : ∃ X Y : Matrix (Fin g) (Fin g) ℝ, Ω = X.map Complex.ofReal + Complex.I • Y.map Complex.ofReal :=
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
  have c : Y.map ((↑) : ℝ → ℂ) * (Y⁻¹).map Complex.ofReal = 1 := by rw [← w132942, mul_nonsing_inv _ u, one]
  have w443008 : w836993 (w382696 (X.map Complex.ofReal + Complex.I • Y.map Complex.ofReal))
      (fromBlocks (Y⁻¹ * X) Y⁻¹ (-(Y + X * Y⁻¹ * X)) (-(X * Y⁻¹))) := by
    constructor
    · rw [fromBlocks_map, fromCols_mul_fromBlocks]
      simp only [Matrix.map_neg _ Complex.ofReal_neg, Matrix.map_add _ Complex.ofReal_add, w132942,
        Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul, ← Matrix.mul_assoc, c]
      ext a (b | b)
      · simp [mul_add, ← mul_assoc]
        ring
      · simp
    · obtain ⟨L, hL⟩ := h.w867373
      convert L.bijective.comp (Equiv.sumArrowEquivProdArrow _ _ ℝ).bijective using 1
      ext x a
      simp [hL, w242173.K.w443008, w242173.K.w040329, mulVec, dotProduct, Fintype.sum_sum_type, one_apply,
        Equiv.sumArrowEquivProdArrow]
  refine ⟨_, w443008, w443008.v806608, by rw [transpose_neg, J_transpose], ?_, ?_⟩
  · have := (w133949 hY hY.inv).conjTranspose_mul_mul_same (B := fromBlocks 1 0 X 1)
      (mulVec_injective_of_isUnit (by simp [isUnit_iff_isUnit_det]))
    convert this using 1
    rw [Matrix.map_neg _ Int.cast_neg, show (J (Fin g) ℤ).map ((↑) : ℤ → ℝ) = J (Fin g) ℝ from
      map_J _ (Int.castRingHom ℝ), J, fromBlocks_neg, fromBlocks_transpose, conjTranspose_eq_transpose_of_trivial,
      fromBlocks_transpose]
    simp [fromBlocks_multiply, transpose_nonsing_inv, hX, w502759, Matrix.mul_assoc]
  · rw [det_neg]
    exact (isUnit_one.neg.pow _).mul (isUnit_det_J _ _)

theorem w756920 {P : Matrix (Fin g) κ ℂ} (h : w836993 P j) (alt : Eᵀ = -E) (pos : (jᵀ * E.map ((↑) : ℤ → ℝ)).PosDef) :
    ∃ (Ω N : Matrix (Fin g) (Fin g) ℂ) (C : Matrix (Fin g ⊕ Fin g) κ ℤ), w242173.K.w421579 Ω ∧ N.det ≠ 0 ∧
      N * (w382696 Ω * C.map ((↑) : ℤ → ℂ)) = P ∧ Cᵀ * -J (Fin g) ℤ * C = E := by
  have card : Fintype.card κ = 2 * g := by
    simpa [Module.finrank_pi_fintype, mul_comm] using (LinearEquiv.ofBijective (w263432 P) h.2).finrank_eq
  obtain ⟨C, hC⟩ := w224059 alt card.le
  have hC' : (C.map ((↑) : ℤ → ℝ))ᵀ * -J (Fin g) ℝ * C.map ((↑) : ℤ → ℝ) = E.map ((↑) : ℤ → ℝ) := by
    rw [← hC, ← map_J _ (Int.castRingHom ℝ)]
    ext u v
    simp only [mul_apply, map_apply, transpose_apply, Matrix.neg_apply, Int.cast_sum, Int.cast_mul, Int.cast_neg,
      eq_intCast]
  have u : IsUnit (E.map ((↑) : ℤ → ℝ)).det := by
    have := (isUnit_iff_isUnit_det _).1 pos.isUnit
    rw [det_mul] at this
    exact isUnit_of_mul_isUnit_right this
  obtain ⟨C', l⟩ : ∃ C' : Matrix κ (Fin g ⊕ Fin g) ℝ, C' * C.map ((↑) : ℤ → ℝ) = 1 :=
    ⟨(E.map ((↑) : ℤ → ℝ))⁻¹ * ((C.map ((↑) : ℤ → ℝ))ᵀ * -J (Fin g) ℝ), by
      rw [Matrix.mul_assoc, hC', nonsing_inv_mul _ u]⟩
  have r : C.map ((↑) : ℤ → ℝ) * C' = 1 := (mul_eq_one_comm_of_card_eq _ _ _ (by simp [card, two_mul])).1 l
  have one : (1 : Matrix κ κ ℝ).map ((↑) : ℝ → ℂ) = 1 := Matrix.map_one _ Complex.ofReal_zero Complex.ofReal_one
  obtain ⟨Ω, N, w976298, hN⟩ := w323507 (P := P * C'.map Complex.ofReal) (j := C.map ((↑) : ℤ → ℝ) * j * C')
    (by rw [Matrix.mul_assoc, ← w132942, ← Matrix.mul_assoc, ← Matrix.mul_assoc, l, Matrix.one_mul,
      w132942, ← Matrix.mul_assoc, h.1, Matrix.smul_mul])
    (by rw [Matrix.mul_assoc _ C', ← Matrix.mul_assoc C', ← Matrix.mul_assoc C', l, Matrix.one_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc j, h.v806608, Matrix.neg_mul, Matrix.one_mul, Matrix.mul_neg, r])
    (by
      have := pos.conjTranspose_mul_mul_same (B := C') (Function.LeftInverse.injective
        (g := (C.map ((↑) : ℤ → ℝ)).mulVec) fun x => by rw [mulVec_mulVec, r, one_mulVec])
      convert this using 1
      simp only [← hC', conjTranspose_eq_transpose_of_trivial, transpose_mul, Matrix.mul_assoc, r, Matrix.mul_one])
  have e : N * (w382696 Ω * C.map ((↑) : ℤ → ℂ)) = P := by
    rw [← Matrix.mul_assoc, hN, show C.map ((↑) : ℤ → ℂ) = (C.map ((↑) : ℤ → ℝ)).map Complex.ofReal by ext; simp,
      Matrix.mul_assoc, ← w132942, l, one, Matrix.mul_one]
  refine ⟨Ω, N, C, w976298, ((isUnit_iff_isUnit_det _).1 (mulVec_surjective_iff_isUnit.1 fun w => ?_)).ne_zero, e, hC⟩
  obtain ⟨x, hx⟩ := h.2.2 w
  exact ⟨(w382696 Ω * C.map ((↑) : ℤ → ℂ)) *ᵥ fun i => (x i : ℂ), by rw [mulVec_mulVec, e]; exact hx⟩

end w595962
