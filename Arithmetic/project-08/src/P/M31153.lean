module
public import P.M73293

@[expose] public section

namespace w387988

open NumberField Module Finset

variable {F : Type} [Field F] [NumberField F]

private lemma w835067 (n : ℕ) : 2 * ∑ i : Fin n, #(Ioi i) = n * (n - 1) := by
  simp_rw [Fin.card_Ioi]
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ n - 1 - i) n,
    sum_range_reflect (fun i ↦ i) n, mul_comm, sum_range_id_mul_two]

private lemma w119240 (pb : PowerBasis ℚ F) {B : ℝ}
    (h : ∀ φ : F →+* ℂ, ‖φ pb.gen‖ ≤ B) :
    |(Algebra.discr ℚ pb.basis : ℝ)| ≤ (2 * B) ^ (pb.dim * (pb.dim - 1)) := by
  have hcard : Fintype.card (Fin pb.dim) = Fintype.card (F →ₐ[ℚ] ℂ) := by
    rw [Fintype.card_fin, AlgHom.card, pb.finrank]
  let e := Fintype.equivOfCardEq hcard
  have hdiff (i j : Fin pb.dim) : ‖e j pb.gen - e i pb.gen‖ ≤ 2 * B := by
    calc ‖e j pb.gen - e i pb.gen‖ ≤ ‖e j pb.gen‖ + ‖e i pb.gen‖ := norm_sub_le _ _
      _ ≤ B + B := add_le_add (h (e j).toRingHom) (h (e i).toRingHom)
      _ = 2 * B := by ring
  rw [← Complex.norm_ratCast, ← eq_ratCast (algebraMap ℚ ℂ),
    Algebra.discr_powerBasis_eq_prod ℚ ℂ pb e, norm_prod]
  calc ∏ i, ‖∏ j ∈ Ioi i, (e j pb.gen - e i pb.gen) ^ 2‖
      ≤ ∏ i : Fin pb.dim, ((2 * B) ^ 2) ^ #(Ioi i) := by
        gcongr with i
        rw [norm_prod, ← prod_const]
        gcongr with j
        rw [norm_pow]
        gcongr
        exact hdiff i j
    _ = (2 * B) ^ (pb.dim * (pb.dim - 1)) := by
        rw [prod_pow_eq_pow_sum, ← pow_mul, w835067]

private lemma w330297 (pb : PowerBasis ℚ F)
    (hx : IsIntegral ℤ pb.gen) : |(discr F : ℚ)| ≤ |Algebra.discr ℚ pb.basis| := by
  let b := integralBasis F
  let v := pb.basis.reindex (pb.basis.indexEquiv b)
  have w573381 (i) : IsIntegral ℤ (v i) := by
    simpa [v] using hx.pow _
  let Q : Matrix _ _ ℤ := fun i j ↦ (RingOfIntegers.basis F).repr ⟨v j, w573381 j⟩ i
  have hPQ : b.toMatrix v = (Int.castRingHom ℚ).mapMatrix Q := by
    ext i j
    simp only [Basis.toMatrix_apply, Q]
    exact integralBasis_repr_apply F ⟨v j, w573381 j⟩ i
  have w619250 : Matrix.vecMul b ((b.toMatrix v).map (algebraMap ℚ F)) = v := by
    funext j
    rw [← b.sum_toMatrix_smul_self v j]
    simp [Matrix.vecMul, dotProduct, Algebra.smul_def, mul_comm]
  have w099030 := Algebra.discr_of_matrix_vecMul b (b.toMatrix v)
  rw [w619250, hPQ, ← RingHom.map_det, eq_intCast, Basis.coe_reindex, Algebra.discr_reindex,
    ← coe_discr] at w099030
  have hQ : Q.det ≠ 0 := by
    rintro h0
    apply Algebra.discr_not_zero_of_basis ℚ pb.basis
    rw [w099030, h0]
    simp
  rw [w099030, abs_mul, abs_pow]
  refine le_mul_of_one_le_left (abs_nonneg _) (one_le_pow₀ ?_)
  exact_mod_cast Int.one_le_abs hQ

theorem w493383 : w483628 := by
  intro F _ _ x B _ hx hadj hbound
  have hxQ : IsIntegral ℚ x := hx.tower_top
  let pb := PowerBasis.ofAdjoinEqTop hxQ
    (Algebra.adjoin_eq_top_of_primitive_element hxQ.isAlgebraic hadj)
  have hgen : pb.gen = x := rfl
  have hdim : pb.dim = finrank ℚ F := pb.finrank.symm
  have hle : |(discr F : ℝ)| ≤ (2 * B) ^ (pb.dim * (pb.dim - 1)) := by
    refine le_trans ?_ (w119240 pb (hgen ▸ hbound))
    exact_mod_cast w330297 pb (hgen ▸ hx)
  have hpos : 0 < |(discr F : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr (discr_ne_zero F))
  have hd : 1 ≤ finrank ℚ F := finrank_pos
  calc Real.log |(discr F : ℝ)| ≤ Real.log ((2 * B) ^ (pb.dim * (pb.dim - 1))) :=
        Real.log_le_log hpos hle
    _ = finrank ℚ F * ((finrank ℚ F : ℝ) - 1) * Real.log (2 * B) := by
        rw [Real.log_pow, hdim, Nat.cast_mul, Nat.cast_sub hd, Nat.cast_one]

end w387988
