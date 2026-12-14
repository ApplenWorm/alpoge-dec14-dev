import P.M83125

noncomputable section
open Matrix InnerProductSpace Module
open scoped InnerProductSpace ComplexOrder

namespace w341306.w776185.w064955
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {p : ℕ} (x : Fin p → V)

theorem v479103 : 0 ≤ w923969 x := (Complex.nonneg_iff.1 (posSemidef_gram ℂ x).det_nonneg).1

theorem v373408 : 0 < w923969 x ↔ LinearIndependent ℂ x := by
  rw [← posDef_gram_iff_linearIndependent]
  refine ⟨fun h => (posSemidef_gram ℂ x).posDef_iff_isUnit.2 ((isUnit_iff_isUnit_det _).2 (Ne.isUnit fun z => ?_)), fun h => (Complex.pos_iff.1 h.det_pos).1⟩
  rw [w923969, z] at h
  exact h.false

theorem v248192 (g : Matrix (Fin p) (Fin p) ℂ) : w923969 (fun a => ∑ b, g a b • x b) = ‖g.det‖ ^ 2 * w923969 x := by
  have e : gram ℂ (fun a => ∑ b, g a b • x b) = gᵀᴴ * gram ℂ x * gᵀ := by
    ext a b
    simp only [gram_apply, inner_sum, sum_inner, inner_smul_left, inner_smul_right, mul_apply, conjTranspose_apply, transpose_apply, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun c' _ => by rw [mul_comm]; rfl
  rw [w923969, e, det_mul, det_mul, det_conjTranspose, det_transpose, mul_right_comm, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.re_ofReal_mul]
  rfl

theorem v469795 {W : Submodule ℂ V} (e : OrthonormalBasis (Fin p) ℂ W) (h : ∀ b, x b ∈ W) :
    (∀ b, ∑ a, ⟪(e a : V), x b⟫_ℂ • (e a : V) = x b) ∧ ‖(of fun a b => ⟪(e a : V), x b⟫_ℂ).det‖ ^ 2 = w923969 x := by
  have s : ∀ b, ∑ a, ⟪(e a : V), x b⟫_ℂ • (e a : V) = x b := fun b => by simpa using congrArg Subtype.val (e.sum_repr' ⟨x b, h b⟩)
  have o : gram ℂ (fun a => (e a : V)) = 1 := gram_eq_one_iff_orthonormal.2 (W.subtypeₗᵢ.orthonormal_comp_iff.2 e.orthonormal)
  have k := v248192 (fun a => (e a : V)) (of fun a b => ⟪(e a : V), x b⟫_ℂ)ᵀ
  rw [det_transpose, show w923969 (fun a => (e a : V)) = 1 by rw [w923969, o, det_one, Complex.one_re], mul_one] at k
  exact ⟨s, k.symm.trans (congrArg w923969 (funext s))⟩

theorem v908891 (y : Fin p → V) : ‖(of fun a b => ⟪y a, x b⟫_ℂ).det‖ ^ 2 ≤ w923969 x * ∏ a, ‖y a‖ ^ 2 := by
  by_cases li : LinearIndependent ℂ x
  · have : FiniteDimensional ℂ (Submodule.span ℂ (Set.range x)) := FiniteDimensional.span_of_finite ℂ (Set.finite_range x)
    obtain ⟨f, f1, f2⟩ : ∃ f : Fin p → Submodule.span ℂ (Set.range x), (∀ a, ‖f a‖ ≤ ‖y a‖) ∧ ∀ a u, ⟪f a, u⟫_ℂ = ⟪y a, (u : V)⟫_ℂ :=
      ⟨fun a => (Submodule.span ℂ (Set.range x)).orthogonalProjection (y a), fun a => Submodule.norm_orthogonalProjection_apply_le _ _,
        fun a u => Submodule.inner_orthogonalProjection_eq_of_mem_right u (y a)⟩
    have d := gramSchmidtOrthonormalBasis_det (finrank_span_eq_card li) f
    generalize gramSchmidtOrthonormalBasis (finrank_span_eq_card li) f = e at d
    obtain ⟨s, t⟩ := v469795 x e fun b => Submodule.subset_span ⟨b, rfl⟩
    have m : (of fun a b => ⟪y a, x b⟫_ℂ) = (e.toBasis.toMatrix f)ᴴ * of fun a b => ⟪(e a : V), x b⟫_ℂ := by
      ext a b
      rw [of_apply, mul_apply]
      conv_lhs => rw [← s b, inner_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [inner_smul_right, ← f2, conjTranspose_apply, Basis.toMatrix_apply, e.coe_toBasis_repr_apply, e.repr_apply_apply, of_apply, mul_comm, ← inner_conj_symm]
      rfl
    rw [m, det_mul, norm_mul, mul_pow, t, mul_comm, det_conjTranspose, norm_star, ← Basis.det_apply, d, norm_prod, ← Finset.prod_pow]
    refine mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun _ _ => sq_nonneg _) fun a _ => pow_le_pow_left₀ (norm_nonneg _) ?_ 2) (v479103 x)
    exact (norm_inner_le_norm _ _).trans (by rw [e.orthonormal.1, one_mul]; exact f1 a)
  · obtain ⟨c, z, i, n⟩ := Fintype.not_linearIndependent_iff.1 li
    rw [exists_mulVec_eq_zero_iff.1 ⟨c, fun q => n (congrFun q i), funext fun a => by
      simpa [inner_sum, inner_smul_right, mulVec, dotProduct, mul_comm] using congrArg (⟪y a, ·⟫_ℂ) z⟩, norm_zero, zero_pow two_ne_zero]
    exact mul_nonneg (v479103 x) (Finset.prod_nonneg fun _ _ => sq_nonneg _)

theorem v257266 : w923969 x ≤ ∏ a, ‖x a‖ ^ 2 := by
  rcases (v479103 x).eq_or_lt with z | h
  · exact z ▸ Finset.prod_nonneg fun _ _ => sq_nonneg _
  · exact le_of_mul_le_mul_left (((sq _).symm.trans_le (pow_le_pow_left₀ h.le (Complex.re_le_norm _) 2)).trans (v908891 x x)) h

theorem v761929 (h : 0 < w923969 x) : ∃ y : Fin p → V, Orthonormal ℂ y ∧ Submodule.span ℂ (Set.range y) = Submodule.span ℂ (Set.range x) ∧
    ‖(of fun a b => ⟪y a, x b⟫_ℂ).det‖ ^ 2 = w923969 x := by
  have : FiniteDimensional ℂ (Submodule.span ℂ (Set.range x)) := FiniteDimensional.span_of_finite ℂ (Set.finite_range x)
  have e := gramSchmidtOrthonormalBasis (finrank_span_eq_card ((v373408 x).1 h)) 0
  obtain ⟨s, t⟩ := v469795 x e fun b => Submodule.subset_span ⟨b, rfl⟩
  refine ⟨fun a => e a, (Submodule.span ℂ (Set.range x)).subtypeₗᵢ.orthonormal_comp_iff.2 e.orthonormal, le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_), t⟩
  · rintro _ ⟨a, rfl⟩
    exact (e a).2
  · rintro _ ⟨b, rfl⟩
    rw [← s b]
    exact Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)

end w341306.w776185.w064955
