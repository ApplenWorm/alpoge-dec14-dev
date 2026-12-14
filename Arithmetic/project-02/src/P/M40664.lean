import P.M73727

noncomputable section

open NumberField Module Polynomial

namespace w439130.w705092.w564828
open v746865

namespace w288939

theorem w063144 {F ι : Type} [Field F] [NumberField F] [Fintype ι] [DecidableEq ι] (b : Basis ι ℚ F)
    (hb : ∀ i, IsIntegral ℤ (b i)) : |(NumberField.discr F : ℚ)| ≤ |Algebra.discr ℚ b| := by
  have h0 := Algebra.discr_not_zero_of_basis ℚ b
  set c := (integralBasis F).reindex ((integralBasis F).indexEquiv b) with hc
  have hint : IsIntegral ℤ (c.toMatrix b).det := by
    refine IsIntegral.det fun i j => ?_
    have := integralBasis_repr_apply F ⟨b j, hb j⟩ (((integralBasis F).indexEquiv b).symm i)
    rw [hc, Basis.toMatrix_apply, Basis.repr_reindex_apply]
    exact this ▸ isIntegral_algebraMap
  obtain ⟨r, hr⟩ := IsIntegrallyClosed.isIntegral_iff.1 hint
  have h : Algebra.discr ℚ b = (r : ℚ) ^ 2 * NumberField.discr F := by
    rw [← c.toMatrix_map_vecMul b, Algebra.discr_of_matrix_vecMul, ← hr, hc, Basis.coe_reindex,
      Algebra.discr_reindex, coe_discr]
    simp
  have hr0 : r ≠ 0 := by
    rintro rfl
    simp [h] at h0
  have h1 : (1 : ℚ) ≤ (r : ℚ) ^ 2 := by exact_mod_cast (one_le_sq_iff_one_le_abs r).2 (Int.one_le_abs hr0)
  rw [h, abs_mul, abs_of_nonneg (by positivity : (0 : ℚ) ≤ (r : ℚ) ^ 2)]
  exact le_mul_of_one_le_left (abs_nonneg _) h1

theorem w119240 {F : Type} [Field F] [NumberField F] (pb : PowerBasis ℚ F) {ρ : ℝ}
    (h : ∀ σ : F →ₐ[ℚ] ℂ, ‖σ pb.gen‖ ≤ ρ) :
    |(Algebra.discr ℚ pb.basis : ℝ)| ≤ (2 * ρ) ^ ((pb.dim - 1) * pb.dim) := by
  have e : Fin pb.dim ≃ (F →ₐ[ℚ] ℂ) := by
    refine Fintype.equivOfCardEq ?_
    rw [Fintype.card_fin, AlgHom.card, pb.finrank]
  have h1 := congrArg norm (Algebra.discr_powerBasis_eq_prod ℚ ℂ pb e)
  rw [eq_ratCast, Complex.norm_ratCast] at h1
  have h2 : ∏ i : Fin pb.dim, ∏ _j ∈ Finset.Ioi i, (2 * ρ) * (2 * ρ) = (2 * ρ) ^ ((pb.dim - 1) * pb.dim) := by
    rw [Finset.prod_prod_Ioi_mul_eq_prod_prod_off_diag fun _ _ => 2 * ρ]
    simp [Finset.card_compl, ← pow_mul]
  rw [h1, ← h2, norm_prod]
  refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => ?_
  rw [norm_prod]
  refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun j _ => ?_
  have h3 : ‖e j pb.gen - e i pb.gen‖ ≤ 2 * ρ := (norm_sub_le _ _).trans (by linarith [h (e i), h (e j)])
  rw [norm_pow, sq]
  exact mul_self_le_mul_self (norm_nonneg _) h3

theorem w861912 {F : Type} [Field F] [NumberField F] (pb : PowerBasis ℚ F) {d m : ℕ} (hd : 0 < d) (hm : 0 < m)
    (h : pb.gen ^ d = m) (hdim : pb.dim ≤ d) :
    Real.log |(NumberField.discr F : ℝ)| ≤ finrank ℚ F * ((d - 1) * (Real.log 2 + Real.log m / d)) := by
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  set ρ : ℝ := (m : ℝ) ^ (d : ℝ)⁻¹ with hρ
  have w653026 : 1 ≤ ρ := Real.one_le_rpow hm1 (by positivity)
  have w457600 : ρ ^ d = m := Real.rpow_inv_natCast_pow (by positivity) hd.ne'
  have hgen : IsIntegral ℤ pb.gen := IsIntegral.of_pow hd (h ▸ isIntegral_natCast m)
  have h1 := w063144 pb.basis fun i => by simpa using hgen.pow i
  have h2 := w119240 pb (ρ := ρ) fun σ => by
    refine le_of_eq ((pow_left_inj₀ (norm_nonneg _) (by positivity) hd.ne').1 ?_)
    rw [← norm_pow, ← map_pow, h, w457600, map_natCast, Complex.norm_natCast]
  have h3 : |(NumberField.discr F : ℝ)| ≤ (2 * ρ) ^ ((d - 1) * pb.dim) := by
    refine le_trans (by exact_mod_cast h1) (h2.trans ?_)
    exact pow_le_pow_right₀ (by linarith) (Nat.mul_le_mul_right _ (Nat.sub_le_sub_right hdim 1))
  have h4 : (0 : ℝ) < |(NumberField.discr F : ℝ)| := abs_pos.2 (Int.cast_ne_zero.2 (discr_ne_zero F))
  refine (Real.log_le_log h4 h3).trans (le_of_eq ?_)
  rw [Real.log_pow, Real.log_mul two_ne_zero (by positivity), hρ, Real.log_rpow (by positivity), pb.finrank,
    Nat.cast_mul, Nat.cast_sub hd]
  push_cast
  ring

end w288939

theorem w415233 : w288939 := by
  intro d m hd hm
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (m : ℂ) hd
  have hint : IsIntegral ℚ z := IsIntegral.of_pow hd (hz ▸ isIntegral_natCast m)
  let F := IntermediateField.adjoin ℚ {z}
  have : FiniteDimensional ℚ F := IntermediateField.adjoin.finiteDimensional hint
  have : NumberField F := NumberField.of_module_finite ℚ F
  let pb := IntermediateField.adjoin.powerBasis hint
  have hgen : pb.gen ^ d = (m : F) := Subtype.ext (by simpa [pb] using hz)
  have hdim : pb.dim ≤ d := by
    have := minpoly.degree_le_of_ne_zero ℚ z (X_pow_sub_C_ne_zero hd (m : ℚ)) (by simp [hz])
    rw [degree_X_pow_sub_C hd] at this
    exact natDegree_le_of_degree_le this
  exact ⟨F, inferInstance, inferInstance, pb.gen, hgen, pb.finrank ▸ hdim, w288939.w861912 pb hd hm hgen hdim⟩

end w439130.w705092.w564828
