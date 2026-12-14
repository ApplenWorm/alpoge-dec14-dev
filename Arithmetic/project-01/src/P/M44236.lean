import P.M13966

noncomputable section
namespace w439130.w078010
open NumberField NumberField.mixedEmbedding Matrix MeasureTheory
open w439130.v447140.v804606 (w729542 w134705)
open scoped Classical Kronecker

namespace w419392

variable (F : Type) [Field F] [NumberField F] (n : ℕ)

def w471128 : Module.Free.ChooseBasisIndex ℤ (𝓞 F) ≃ index F :=
  Fintype.equivOfCardEq (by
    rw [← Module.finrank_eq_card_chooseBasisIndex, RingOfIntegers.rank,
      ← NumberField.mixedEmbedding.finrank (K := F),
      Module.finrank_eq_card_basis (mixedEmbedding.stdBasis F)])

def w390784 : Matrix (index F) (index F) ℝ :=
  (mixedEmbedding.stdBasis F).toMatrix ((latticeBasis F).reindex (w471128 F))

theorem w349698 :
    |(w390784 F).det| = (2⁻¹ : ℝ) ^ InfinitePlace.nrComplexPlaces F * Real.sqrt |(discr F : ℝ)| := by
  have h := ZSpan.measure_fundamentalDomain ((latticeBasis F).reindex (w471128 F))
    volume (mixedEmbedding.stdBasis F)
  rw [ZSpan.fundamentalDomain_reindex, volume_fundamentalDomain_latticeBasis,
    volume_fundamentalDomain_stdBasis, mul_one] at h
  have h2 := congrArg ENNReal.toReal h
  rw [ENNReal.toReal_ofReal (abs_nonneg _)] at h2
  rw [w390784, ← Module.Basis.det_apply, ← h2, ENNReal.toReal_mul, ENNReal.toReal_pow,
    ENNReal.toReal_inv, ENNReal.toReal_ofNat, ENNReal.coe_toReal, Real.coe_sqrt, coe_nnnorm,
    Int.norm_eq_abs]

theorem w954862 : (w390784 F).det ≠ 0 := by
  intro h
  have h1 := w349698 F
  rw [h, abs_zero] at h1
  have hD : (0 : ℝ) < |(discr F : ℝ)| :=
    abs_pos.2 (by exact_mod_cast NumberField.discr_ne_zero (K := F))
  have h2 : 0 < (2⁻¹ : ℝ) ^ InfinitePlace.nrComplexPlaces F * Real.sqrt |(discr F : ℝ)| :=
    mul_pos (pow_pos (by norm_num) _) (Real.sqrt_pos.2 hD)
  linarith

def w816129 (p : index F × Fin n) : index F × Fin n → ℝ :=
  w729542 F n (Pi.single p.2 (integralBasis F ((w471128 F).symm p.1)))

theorem w560584 :
    Matrix.of (w816129 F n) = (w390784 F)ᵀ ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ) := by
  ext ⟨τ, k⟩ ⟨τ', k'⟩
  simp only [Matrix.of_apply, w816129, w134705, Matrix.kroneckerMap_apply,
    Matrix.transpose_apply, Matrix.one_apply, w390784, Module.Basis.toMatrix_apply,
    Module.Basis.reindex_apply, latticeBasis_apply, Pi.single_apply]
  by_cases h : k' = k
  · subst h
    simp
  · simp [h, Ne.symm h]

theorem w947203 : (Matrix.of (w816129 F n)).det = (w390784 F).det ^ n := by
  rw [w560584, det_kronecker, det_transpose, det_one, one_pow, mul_one, Fintype.card_fin]

def w225562 : Module.Basis (index F × Fin n) ℝ (index F × Fin n → ℝ) :=
  (Pi.basisFun ℝ _).map (Matrix.toLinearEquiv' (Matrix.of (w816129 F n))ᵀ
    (Matrix.invertibleOfIsUnitDet _ (by
      rw [det_transpose, w947203]
      exact (pow_ne_zero _ (w954862 F)).isUnit)))

theorem w527713 (p : index F × Fin n) : w225562 F n p = w816129 F n p := by
  rw [w225562, Module.Basis.map_apply, Pi.basisFun_apply]
  change Matrix.toLin' (Matrix.of (w816129 F n))ᵀ (Pi.single p 1) = _
  rw [Matrix.toLin'_apply, Matrix.mulVec_single_one]
  simp

theorem w014175 :
    ZLattice.covolume (Submodule.span ℤ (Set.range (w225562 F n))) = |(w390784 F).det| ^ n := by
  rw [ZLattice.covolume_eq_measure_fundamentalDomain _ volume
    (ZSpan.isAddFundamentalDomain (w225562 F n) volume), ZSpan.volume_real_fundamentalDomain]
  have h : Matrix.of ⇑(w225562 F n) = Matrix.of (w816129 F n) := by
    ext p q
    rw [Matrix.of_apply, Matrix.of_apply, w527713]
  rw [h, w947203, abs_pow]

def w086687 : (Fin n → 𝓞 F) →ₗ[ℤ] (index F × Fin n → ℝ) :=
  ((w729542 F n).comp ((algebraMap (𝓞 F) F).toAddMonoidHom.compLeft (Fin n))).toIntLinearMap

theorem w537793 (y : Fin n → 𝓞 F) :
    w086687 F n y = w729542 F n fun k => algebraMap (𝓞 F) F (y k) := rfl

omit [NumberField F] in
theorem w487017 (k : Fin n) (x : 𝓞 F) :
    (fun j => algebraMap (𝓞 F) F ((Pi.single k x : Fin n → 𝓞 F) j)) =
      Pi.single k (algebraMap (𝓞 F) F x) := by
  funext j
  by_cases h : j = k
  · subst h; simp
  · simp [h]

theorem w106369 :
    LinearMap.range (w086687 F n) = Submodule.span ℤ (Set.range (w225562 F n)) := by
  apply le_antisymm
  · rintro _ ⟨y, rfl⟩
    let w635820 := Pi.basis fun _ : Fin n => RingOfIntegers.basis F
    rw [← w635820.sum_repr y, map_sum]
    refine Submodule.sum_mem _ fun q _ => ?_
    rw [map_smul]
    refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨(w471128 F q.2, q.1), ?_⟩)
    rw [w527713, w816129, w537793, Pi.basis_apply, w487017,
      Equiv.symm_apply_apply, integralBasis_apply]
  · rw [Submodule.span_le]
    rintro _ ⟨p, rfl⟩
    refine ⟨Pi.single p.2 (RingOfIntegers.basis F ((w471128 F).symm p.1)), ?_⟩
    rw [w527713, w816129, w537793, w487017, integralBasis_apply]

theorem w605575 : Function.Injective (w729542 F n) := by
  refine (injective_iff_map_eq_zero (w729542 F n)).2 fun z hz => ?_
  funext k
  have w257099 : mixedEmbedding F (z k) = 0 := by
    apply (mixedEmbedding.stdBasis F).repr.injective
    ext τ
    have := congrFun hz (τ, k)
    simpa [w134705] using this
  simpa using (map_eq_zero_iff _ (mixedEmbedding F).injective).1 w257099

theorem w160117 :
    (Submodule.span ℤ (Set.range (w225562 F n))).toAddSubgroup =
      (w599833 F n).map (w729542 F n) := by
  rw [← w106369]
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨fun k => algebraMap (𝓞 F) F (x k), fun k => (x k).isIntegral_coe, rfl⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨fun k => ⟨z k, hz k⟩, rfl⟩

end w419392

open w419392 in
theorem w854541 : w419392 := by
  intro F _ _ n Λ N hN hle hden
  set L₀ := Submodule.span ℤ (Set.range (w225562 F n)) with w706792
  set L := (Λ.map (w729542 F n)).toIntSubmodule with hL
  have w925861 : L₀ ≤ L := by
    intro y hy
    have hy' : y ∈ L₀.toAddSubgroup := hy
    rw [w706792, w160117] at hy'
    exact AddSubgroup.map_mono hle hy'
  have hmul : ∀ y ∈ L, (N : ℤ) • y ∈ L₀ := by
    rintro _ ⟨z, hz, rfl⟩
    have h : (N : ℤ) • w729542 F n z ∈ L₀.toAddSubgroup := by
      rw [w706792, w160117, ← map_zsmul]
      refine ⟨(N : ℤ) • z, fun k => ?_, rfl⟩
      simpa [Pi.smul_apply, zsmul_eq_mul] using hden z hz k
    exact h
  have : DiscreteTopology L := by
    refine DiscreteTopology.of_continuous_injective
      (f := fun y : L => (⟨(N : ℤ) • (y : index F × Fin n → ℝ), hmul y y.2⟩ : L₀))
      ((continuous_const_smul _).comp continuous_subtype_val |>.subtype_mk _) ?_
    intro y y' h
    have h' : (N : ℤ) • (y : index F × Fin n → ℝ) = (N : ℤ) • (y' : index F × Fin n → ℝ) :=
      congrArg Subtype.val h
    exact Subtype.ext (smul_right_injective _ (by exact_mod_cast hN.ne') h')
  have : IsZLattice ℝ L := ⟨by
    refine eq_top_iff.2 ?_
    rw [← (IsZLattice.span_top : Submodule.span ℝ (L₀ : Set (index F × Fin n → ℝ)) = ⊤)]
    exact Submodule.span_mono w925861⟩
  refine ⟨L, inferInstance, inferInstance, ?_, ?_⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact ⟨z, hz, rfl⟩
  · have hrel : L₀.toAddSubgroup.relIndex L.toAddSubgroup =
        ((w599833 F n).addSubgroupOf Λ).index := by
      rw [w160117]
      exact AddSubgroup.relIndex_map_map_of_injective _ _ (w605575 F n)
    have hcov := ZLattice.covolume_div_covolume_eq_relIndex L₀ L w925861
    rw [hrel, div_eq_iff (ZLattice.covolume_pos L volume).ne'] at hcov
    rw [mul_comm, ← hcov, w014175, w349698]
    refine pow_le_pow_left₀ (by positivity) ?_ _
    exact mul_le_of_le_one_left (Real.sqrt_nonneg _) (pow_le_one₀ (by norm_num) (by norm_num))

end w439130.w078010
