import P.M01729
import P.M27224
import P.M82692

namespace w595962

open Matrix w826873 Module RealInnerProductSpace MatrixOrder

variable {κ κ' : Type} [Fintype κ] [DecidableEq κ] [Fintype κ'] [DecidableEq κ'] {j : Matrix κ κ ℝ}
  {j' : Matrix κ' κ' ℝ} {E : Matrix κ κ ℤ} {E' : Matrix κ' κ' ℤ} {a : Matrix κ' κ ℤ} {d k t : ℕ}

def w821198 (j : Matrix κ κ ℝ) (j' : Matrix κ' κ' ℝ) : AddSubgroup (Matrix κ' κ ℤ) where
  carrier := {a | a.map ((↑) : ℤ → ℝ) * j = j' * a.map ((↑) : ℤ → ℝ)}
  zero_mem' := by simp
  add_mem' {a b} ha hb := by
    rw [Set.mem_ofPred_eq, Matrix.map_add _ Int.cast_add, Matrix.add_mul, Matrix.mul_add, ha, hb]
  neg_mem' {a} ha := by rw [Set.mem_ofPred_eq, Matrix.map_neg _ Int.cast_neg, Matrix.neg_mul, Matrix.mul_neg, ha]

omit [DecidableEq κ] [DecidableEq κ'] in
theorem w660603 {w976281 : Type} [Fintype w976281] {j'' : Matrix w976281 w976281 ℝ} {b : Matrix w976281 κ' ℤ}
    (hb : b ∈ w821198 j' j'') (ha : a ∈ w821198 j j') : b * a ∈ w821198 j j'' :=
  show Matrix.map _ _ * j = j'' * Matrix.map _ _ by
    rw [w357599, Matrix.mul_assoc, ha, ← Matrix.mul_assoc, hb, Matrix.mul_assoc]

theorem w610503 {a : Matrix κ κ ℤ} : a ∈ w821198 j j ↔ a ∈ w731685 j :=
  ⟨fun h _ e => e ▸ h.symm, fun h => (h j rfl).symm⟩

omit [DecidableEq κ'] in
theorem v431334.w267438 (h : v431334 j E) (ha : a ∈ w821198 j j') (E' : Matrix κ' κ' ℤ) :
    jᵀ * E.map ((↑) : ℤ → ℝ) * (E⁻¹ * aᵀ * E').map ((↑) : ℤ → ℝ) =
      (a.map ((↑) : ℤ → ℝ))ᵀ * (j'ᵀ * E'.map ((↑) : ℤ → ℝ)) := by
  rw [Matrix.mul_assoc, ← w357599, Matrix.mul_assoc, mul_nonsing_inv_cancel_left _ _ h.w650114,
    w357599, transpose_map, ← Matrix.mul_assoc, ← transpose_mul, ha, transpose_mul, Matrix.mul_assoc]

theorem v431334.w084155 (h : v431334 j E) : jᵀ * E.map ((↑) : ℤ → ℝ) * j = E.map (↑) := by
  rw [← h.positive.isHermitian.eq, conjTranspose_eq_transpose_of_trivial, transpose_mul, transpose_transpose,
    ← transpose_map, h.alternating, Matrix.map_neg _ Int.cast_neg, mul_assoc, h.square, neg_mul_neg, mul_one]

theorem v431334.w181385 (h : v431334 j E) (h' : v431334 j' E') (ha : a ∈ w821198 j j') :
    E⁻¹ * aᵀ * E' ∈ w821198 j' j := by
  have u := (isUnit_iff_isUnit_det _).1 h.positive.isUnit
  change Matrix.map _ _ * j' = j * Matrix.map _ _
  rw [← nonsing_inv_mul_cancel_left _ (_ * j') u, ← nonsing_inv_mul_cancel_left _ (j * _) u, ← Matrix.mul_assoc _ _ j',
    h.w267438 ha, ← Matrix.mul_assoc _ j, h.w084155, Matrix.mul_assoc _ _ j', h'.w084155,
    ← w357599, Matrix.mul_assoc E⁻¹, mul_nonsing_inv_cancel_left _ _ h.w650114, w357599,
    transpose_map]

theorem v431334.v406155 (h : v431334 j E) (h' : v431334 j' E') (a : Matrix κ' κ ℤ) :
    E'⁻¹ * (E⁻¹ * aᵀ * E')ᵀ * E = a := by
  have inv : (E⁻¹)ᵀ = -E⁻¹ := by
    rw [transpose_nonsing_inv, h.alternating]
    exact inv_eq_left_inv (by rw [neg_mul_neg, nonsing_inv_mul _ h.w650114])
  rw [transpose_mul, transpose_mul, transpose_transpose, inv, h'.alternating, Matrix.mul_neg, Matrix.mul_neg,
    Matrix.neg_mul, neg_neg, nonsing_inv_mul_cancel_left _ _ h'.w650114,
    nonsing_inv_mul_cancel_right _ _ h.w650114]

theorem v431334.w252295 (h : v431334 j E) (h' : v431334 j' E') :
    ∃ ι : w821198 j j' →+ EuclideanSpace ℝ (κ × κ'), Function.Injective ι ∧
      ∀ a b, ⟪ι a, ι b⟫ = (E⁻¹ * b.1ᵀ * E' * a.1).trace := by
  obtain ⟨_, ⟨U, rfl⟩, hU⟩ := CStarAlgebra.isStrictlyPositive_iff_eq_star_mul_self.1 h.positive.isStrictlyPositive
  obtain ⟨W, w406260, hW⟩ := CStarAlgebra.isStrictlyPositive_iff_eq_star_mul_self.1 h'.positive.isStrictlyPositive
  rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at hU hW
  let f (a : w821198 j j') := W * a.1.map ((↑) : ℤ → ℝ) * (U⁻¹).val
  refine ⟨.mk' (fun a => WithLp.toLp 2 fun x => f a x.2 x.1) fun a b => ?_, fun a b e => ?_, fun a b => ?_⟩
  · ext x
    simp [f, Matrix.map_add _ Int.cast_add, Matrix.add_mul, Matrix.mul_add]
  · have e' : f a = f b := Matrix.ext fun x y => congrFun (congrArg WithLp.ofLp e) (y, x)
    have := congrArg (W⁻¹ * · * U.val) e'
    simp only [f, Matrix.mul_assoc, Units.inv_mul, Matrix.mul_one,
      nonsing_inv_mul_cancel_left _ _ ((isUnit_iff_isUnit_det _).1 w406260)] at this
    exact Subtype.ext (map_injective Int.cast_injective this)
  · have e := h.w267438 b.2 E'
    rw [hU, hW] at e
    have t (X : Matrix κ κ ℤ) : ((X.trace : ℤ) : ℝ) = (X.map (↑)).trace := by simp [trace]
    have : (f b)ᵀ * f a = U.val * (E⁻¹ * b.1ᵀ * E' * a.1).map ((↑) : ℤ → ℝ) * (U⁻¹).val := by
      rw [w357599, ← Matrix.one_mul U.val, ← transpose_one, ← U.mul_inv, transpose_mul U.val,
        mul_assoc _ _ U.val, Matrix.mul_assoc _ (_ * U.val), ← Matrix.mul_assoc (_ * U.val), e]
      simp only [f, transpose_mul, Matrix.mul_assoc]
    replace this := congrArg trace this
    rw [trace_mul_cycle U.val, Units.inv_mul, one_mul] at this
    rw [t, ← this]
    simp [PiLp.inner_apply, Fintype.sum_prod_type, trace, mul_apply]

theorem v431334.w124169 (h : v431334 j E) (h' : v431334 j' E') (dual : w071226 j' d) (d₀ : d ≠ 0)
    (k₀ : k ≠ 0) (ht : Fintype.card κ * Fintype.card κ' ≤ t) {A : Matrix κ κ' ℤ} {B : Matrix κ' κ ℤ}
    (hA : A ∈ w821198 j' j) (hB : B ∈ w821198 j j') (AB : A * B = k • 1) :
    ∃ r ≤ t, ∃ a : Fin r → Matrix κ' κ ℤ, (∀ i, a i ∈ w821198 j j') ∧
      (∀ i, (E⁻¹ * (a i)ᵀ * E' * a i).trace ≤ (d * k * w532063 t) ^ 2) ∧
        ∀ x, (∀ i, (a i).map ((↑) : ℤ → ℝ) *ᵥ x = 0) → x = 0 := by
  obtain ⟨ι, inj, inner⟩ := h.w252295 h'
  obtain ⟨n, n₀, hn⟩ := w664799 (t := t) (ι := ι) (d := d * k) (by simpa using ht)
    (fun m m₀ => by
      have pos := real_inner_self_pos.2 ((map_ne_zero_iff ι inj).2 m₀)
      rw [← one_le_sq_iff₀ (norm_nonneg _), ← real_inner_self_eq_norm_sq]
      rw [inner] at pos ⊢
      exact_mod_cast pos) (mul_ne_zero d₀ k₀) (fun φ => by
      obtain ⟨b, hb⟩ := dual (φ.comp (.mk' (fun x => ⟨_, w660603 (w610503.2 x.2) hB⟩) fun x y =>
        Subtype.ext (Matrix.add_mul ..)))
      refine ⟨⟨_, h'.w181385 h (w660603 hA (w610503.2 b.2))⟩, fun m => ?_⟩
      have e := hb ⟨_, w610503.1 (w660603 m.2 hA)⟩
      rw [AddMonoidHom.comp_apply, AddMonoidHom.mk'_apply, show (⟨_, _⟩ : w821198 j j') = k • m from Subtype.ext (by
        simp only [Matrix.mul_assoc, AB, Matrix.mul_smul, Matrix.mul_one, AddSubgroupClass.coe_nsmul]),
        map_nsmul, Matrix.mul_assoc, trace_mul_comm] at e
      rw [inner, h'.v406155 h, e]
      simp [mul_assoc]) ⟨B, hB⟩
  let c : w821198 j j' →+ Matrix κ' κ ℝ := (Int.castAddHom ℝ).mapMatrix.comp (w821198 j j').subtype
  obtain ⟨f, mem, span, -⟩ := Submodule.exists_fun_fin_finrank_span_eq ℝ
    (c '' {b | ‖ι b‖ ≤ (d * k * w532063 t : ℕ)})
  choose a short ha using mem
  refine ⟨_, (Submodule.finrank_le _).trans (by simpa [finrank_matrix, mul_comm] using ht), fun i => a i,
    fun i => (a i).2, fun i => ?_, fun x hx => ?_⟩
  · have := pow_le_pow_left₀ (norm_nonneg _) (short i) 2
    rw [← real_inner_self_eq_norm_sq, inner] at this
    exact_mod_cast this
  · have all : ∀ X ∈ Submodule.span ℝ (Set.range f), X *ᵥ x = 0 := fun X hX =>
      (Submodule.span_le (p := LinearMap.ker ((mulVecBilin ℝ ℝ).flip x))).2
        (Set.range_subset_iff.2 fun i => ha i ▸ hx i) hX
    have zero := all (c (n • ⟨B, hB⟩)) ((AddSubgroup.closure_le ((Submodule.span ℝ _).toAddSubgroup.comap c)).2
      (fun b hb => span.ge (Submodule.subset_span ⟨b, hb, rfl⟩)) hn)
    rw [map_nsmul, smul_mulVec, smul_eq_zero_iff_right n₀] at zero
    have e := congrArg (A.map ((↑) : ℤ → ℝ) *ᵥ ·) (show B.map ((↑) : ℤ → ℝ) *ᵥ x = 0 from zero)
    have one : (k • (1 : Matrix κ κ ℤ)).map ((↑) : ℤ → ℝ) = k • 1 :=
      (map_nsmul (Int.castRingHom ℝ).mapMatrix k 1).trans (by rw [map_one])
    simpa only [mulVec_mulVec, ← w357599, AB, one, smul_mulVec, one_mulVec, mulVec_zero,
      smul_eq_zero_iff_right k₀] using e

end w595962
