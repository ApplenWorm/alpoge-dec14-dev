import P.M54040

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

end

noncomputable section
namespace w439130.w078010
open NumberField Matrix

namespace w231041

variable {F : Type} [Field F] [NumberField F]

theorem w794822 (w : FinitePlace F) {u : F} (hu : IsIntegral ℤ u) : w u ≤ 1 := by
  rw [← FinitePlace.norm_embedding_eq]
  exact FinitePlace.norm_le_one F (FinitePlace.maximalIdeal w) (⟨u, hu⟩ : 𝓞 F)

theorem w346067 {u : F} (hu : ∀ w : FinitePlace F, w u ≤ 1) :
    IsIntegral ℤ u := by
  obtain ⟨a, rfl⟩ := IsDedekindDomain.HeightOneSpectrum.mem_integers_of_valuation_le_one F u
    fun v => by
      have h := hu (FinitePlace.mk v)
      rw [FinitePlace.mk_apply, FinitePlace.norm_embedding', NNReal.coe_le_one] at h
      exact (WithZeroMulInt.toNNReal_le_one_iff
        (NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal v)).1 h
  exact RingOfIntegers.isIntegral_coe a

theorem w985936 (w : FinitePlace F) (n : ℕ) : w (n : F) ≤ 1 := by
  simpa using w794822 w (isIntegral_algebraMap (R := ℤ) (A := F) (x := (n : ℤ)))

theorem w393526 {κ : Type} (w : FinitePlace F) (t : Finset κ) (f : κ → F)
    (hf : ∀ j ∈ t, w (f j) ≤ 1) : w (∑ j ∈ t, f j) ≤ 1 := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert j t hj ih =>
    rw [Finset.sum_insert hj]
    refine (FinitePlace.add_le w _ _).trans (max_le (hf j (Finset.mem_insert_self j t)) ?_)
    exact ih fun i hi => hf i (Finset.mem_insert_of_mem hi)

theorem w057580 (t : Finset F) :
    ∃ N : ℕ, 0 < N ∧ ∀ x ∈ t, IsIntegral ℤ ((N : F) * x) := by
  obtain ⟨y, hy, h⟩ := exists_integral_multiples ℤ ℚ t
  refine ⟨y.natAbs, Int.natAbs_pos.2 hy, fun x hx => ?_⟩
  have hyx : IsIntegral ℤ ((y : F) * x) := by simpa [zsmul_eq_mul] using h x hx
  rcases Int.natAbs_eq y with e | e
  · rw [e] at hyx
    simpa using hyx
  · rw [e] at hyx
    simpa using hyx.neg

omit [NumberField F] in
theorem w218659 {ι : Type} [Fintype ι] [DecidableEq ι] {s : ℕ} (V : Matrix ι (Fin s) F)
    (hV : Function.Injective V.mulVec) : ∃ U : Matrix (Fin s) ι F, ∀ a, U *ᵥ (V *ᵥ a) = a := by
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective (Matrix.toLin' V)
    (LinearMap.ker_eq_bot.2 fun x y h => hV (by simpa [Matrix.toLin'_apply] using h))
  refine ⟨LinearMap.toMatrix' g, fun a => ?_⟩
  rw [← Matrix.toLin'_apply, Matrix.toLin'_toMatrix']
  simpa [Matrix.toLin'_apply] using LinearMap.congr_fun hg a

theorem w548689 {ι : Type} [Fintype ι] [DecidableEq ι] {s : ℕ}
    {V : Matrix ι (Fin s) F} {Φ : FinitePlace F → Matrix ι ι F} {S : Finset (FinitePlace F)}
    (hst : w437033 V Φ S) {N : ℕ} (hN : ∀ w ∈ S, ∀ i j, IsIntegral ℤ ((N : F) * (Φ w)⁻¹ i j))
    {a : Fin s → F} (ha : a ∈ w213331 V Φ) (w : FinitePlace F) (l : ι) :
    w ((N : F) * (V *ᵥ a) l) ≤ 1 := by
  have ha' : ∀ (w : FinitePlace F) l, w (((Φ w * V) *ᵥ a) l) ≤ 1 := ha
  obtain ⟨w557112, -, hS⟩ := hst.2 w
  by_cases hw : w ∈ S
  · have e : V *ᵥ a = (Φ w)⁻¹ *ᵥ ((Φ w * V) *ᵥ a) := by
      rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc,
        Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 w557112), Matrix.one_mul]
    have hb : ∀ j, w (((Φ w * V) *ᵥ a) j) ≤ 1 := ha' w
    rw [e]
    generalize (Φ w * V) *ᵥ a = b at hb ⊢
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
    refine w393526 w _ _ fun j _ => ?_
    rw [← mul_assoc, map_mul]
    simpa using mul_le_mul (w794822 w (hN w hw l j)) (hb j) (apply_nonneg w _)
      zero_le_one
  · have h1 := ha' w l
    rw [hS hw, Matrix.one_mul] at h1
    rw [map_mul]
    simpa using mul_le_mul (w985936 w N) h1 (apply_nonneg w _) zero_le_one

end w231041

open w231041 in
theorem w009683 : w231041 := by
  intro F ι _ _ _ _ s V Φ S hst
  classical
  obtain ⟨U, hU⟩ := w218659 V hst.1
  obtain ⟨N, w595136, hN⟩ := w057580
    (Finset.univ.image (fun p : Fin s × ι => U p.1 p.2) ∪
      S.biUnion fun w => Finset.univ.image fun p : ι × ι => (Φ w)⁻¹ p.1 p.2)
  refine ⟨N * N, Nat.mul_pos w595136 w595136, fun a ha k => ?_⟩
  have w814983 : ∀ l, IsIntegral ℤ ((N : F) * (V *ᵥ a) l) := fun l =>
    w346067 fun w => w548689 hst
      (fun w hw i j => hN _ (Finset.mem_union_right _ (Finset.mem_biUnion.2
        ⟨w, hw, Finset.mem_image.2 ⟨(i, j), Finset.mem_univ _, rfl⟩⟩))) ha w l
  have w399732 : ∀ l, IsIntegral ℤ ((N : F) * U k l) := fun l =>
    hN _ (Finset.mem_union_left _ (Finset.mem_image.2 ⟨(k, l), Finset.mem_univ _, rfl⟩))
  have e : ((N * N : ℕ) : F) * a k = ∑ l, ((N : F) * U k l) * ((N : F) * (V *ᵥ a) l) := by
    conv_lhs => rw [← hU a]
    generalize V *ᵥ a = b
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, Nat.cast_mul]
    exact Finset.sum_congr rfl fun l _ => by ring
  rw [e]
  exact IsIntegral.sum _ fun l _ => (w399732 l).mul (w814983 l)

end w439130.w078010

end

namespace w439130.w078010
open NumberField Module

private lemma w441119 (F : Type) [Field F] [NumberField F] :
    0 ≤ Real.log |(NumberField.discr F : ℝ)| := by
  apply Real.log_nonneg
  have h : (1 : ℤ) ≤ |NumberField.discr F| := Int.one_le_abs (NumberField.discr_ne_zero F)
  rw [← Int.cast_abs]
  exact_mod_cast h

private lemma w154249 {n : ℕ} (hn : 0 < n) :
    Real.log (2 * n * n * 2 ^ n) ≤ 2 * n + 1 := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h2 : Real.log 2 < 1 := by have := Real.log_two_lt_d9; norm_num at this ⊢; linarith
  have h2' : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have w555781 : Real.log n ≤ n / 2 - 1 + Real.log 2 := by
    have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < n / 2 by positivity)
    rw [Real.log_div hn'.ne' (by norm_num)] at h
    linarith
  have w354342 : Real.log (2 * n * n * 2 ^ n) =
      Real.log 2 + Real.log n + Real.log n + n * Real.log 2 := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) hn'.ne',
      Real.log_mul (by norm_num) hn'.ne', Real.log_pow]
  rw [w354342]
  nlinarith

theorem w610841 : w497629 := by
  intro F _ _ n m hn hnm
  set d : ℝ := ((finrank ℚ F : ℕ) : ℝ) with w760176
  set w627752 : ℝ := Real.log |(NumberField.discr F : ℝ)| with w970660
  have hd : (1 : ℝ) ≤ d := by
    have : 0 < finrank ℚ F := finrank_pos
    rw [w760176]; exact_mod_cast this
  have w714531 : 0 ≤ Real.log d := Real.log_nonneg hd
  have hD : 0 ≤ w627752 := w441119 F
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hnm' : (n : ℝ) ≤ m := by exact_mod_cast hnm
  have w046396 := w154249 hn
  have hK : (n : ℝ) * Real.log (2 * n * n * 2 ^ n) ≤ 2 * ((m : ℝ) + 1) ^ 2 := by
    have : (n : ℝ) * Real.log (2 * n * n * 2 ^ n) ≤ n * (2 * n + 1) :=
      mul_le_mul_of_nonneg_left w046396 (by linarith)
    nlinarith
  have hA : (n : ℝ) / 2 * w627752 ≤ 2 * ((m : ℝ) + 1) ^ 2 * w627752 :=
    mul_le_mul_of_nonneg_right (by nlinarith) hD
  have hB : d * ((n : ℝ) * Real.log (2 * n * n * 2 ^ n)) ≤ d * (2 * ((m : ℝ) + 1) ^ 2) :=
    mul_le_mul_of_nonneg_left hK (by linarith)
  have hC : 0 ≤ 2 * ((m : ℝ) + 1) ^ 2 * (d * Real.log d) := by positivity
  have hrhs : d * (2 * ((m : ℝ) + 1) ^ 2 * w439130.w906888.w697787 F) =
      d * (2 * ((m : ℝ) + 1) ^ 2) + 2 * ((m : ℝ) + 1) ^ 2 * (d * Real.log d) +
        2 * ((m : ℝ) + 1) ^ 2 * w627752 := by
    simp only [w439130.w906888.w697787, w439130.w906888.w836812]
    rw [← w760176, ← w970660]
    field_simp
  rw [hrhs]
  linarith

end w439130.w078010

noncomputable section
namespace w439130.w078010
open NumberField Module Matrix
open scoped Classical

namespace w291976

variable {F ι : Type} [Field F] [NumberField F] [Fintype ι] {n : ℕ}

theorem w274453 {M : Matrix ι (Fin n) F} {Φ : FinitePlace F → Matrix ι ι F}
    (hunit : ∀ k, Pi.single k 1 ∈ w213331 M Φ) (w : FinitePlace F) (i : ι)
    (l : Fin n) : w ((Φ w * M) i l) ≤ 1 := by
  have h := hunit l w i
  simpa [mulVec_single_one] using h

variable [DecidableEq ι]

omit [NumberField F] in
theorem v533992 {G G' : AddSubgroup (Fin n → F)} (hle : G' ≤ G)
    (w713276 : ((w599833 F n).addSubgroupOf G).index ≠ 0) :
    ((w599833 F n).addSubgroupOf G').index ≠ 0 :=
  fun h => w713276 (AddSubgroup.relIndex_eq_zero_of_le_right hle h)

theorem w156632 (w709065 : w105661) (hfin : w342654)
    (w240005 : w242919) (w388012 : w761962) {M : Matrix ι (Fin n) F}
    {Φ : FinitePlace F → Matrix ι ι F} {S : Finset (FinitePlace F)} (hst : w437033 M Φ S)
    (hunit : ∀ k, Pi.single k 1 ∈ w213331 M Φ) (G : AddSubgroup (Fin n → F))
    (hG : (G : Set (Fin n → F)) = w213331 M Φ) (o : FinitePlace F → ℝ) :
    ∀ T : Finset (FinitePlace F),
      (∀ w ∈ T, ∀ τ : Fin n → ι, w ((Φ w * M).submatrix τ id).det ≤ Real.exp (o w)) →
      ∀ G' : AddSubgroup (Fin n → F), (G' : Set (Fin n → F)) = w124352 M Φ T →
        Real.exp (-∑ w ∈ T, o w) ≤ ((w599833 F n).addSubgroupOf G').index := by
  intro T
  induction T using Finset.induction_on with
  | empty =>
    intro _ G' hG'
    obtain ⟨_, hle', w713276⟩ := hfin F ι n M Φ S ∅ G G' hst hunit hG hG'
    have h1 : (1 : ℝ) ≤ ((w599833 F n).addSubgroupOf G').index := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr (v533992 hle' w713276)
    simpa using h1
  | insert w T hw ih =>
    intro ho G₃ w579846
    obtain ⟨G₁, hG₁⟩ := (w709065 F ι n M Φ T).2
    obtain ⟨G₂, hG₂⟩ := (w709065 F ι n M Φ {w}).2
    have h₁ := ih (fun v w573381 => ho v (Finset.mem_insert_of_mem w573381)) G₁ hG₁
    have h₂ := w240005 F ι n M Φ G₂ w (o w) hG₂ hst.1 (hst.2 w).1 (w274453 hunit w)
      (ho w (Finset.mem_insert_self w T))
    obtain ⟨_, hle', w713276⟩ := hfin F ι n M Φ S (insert w T) G G₃ hst hunit hG w579846
    have h₃ := w388012 F ι n M Φ T w G₁ G₂ G₃ hw (fun v _ => w274453 hunit v) hG₁ hG₂
      w579846 (v533992 hle' w713276)
    have h₃' : (((w599833 F n).addSubgroupOf G₁).index : ℝ) *
        ((w599833 F n).addSubgroupOf G₂).index ≤ ((w599833 F n).addSubgroupOf G₃).index := by
      exact_mod_cast h₃
    rw [Finset.sum_insert hw, neg_add, Real.exp_add, mul_comm]
    exact (mul_le_mul h₁ h₂ (Real.exp_pos _).le (Nat.cast_nonneg _)).trans h₃'

end w291976

open w291976 in
theorem w535135 : w291976 := by
  intro hden w709065 hfin w240005 w388012 hcov F ι _ _ _ _ n M Φ S hst hunit T o ho
  obtain ⟨⟨G, hG⟩, G', hG'⟩ := w709065 F ι n M Φ T
  obtain ⟨N, hN, w697278⟩ := hden F ι n M Φ S hst
  obtain ⟨hint, hle', w713276⟩ := hfin F ι n M Φ S T G G' hst hunit hG hG'
  obtain ⟨L, hdisc, w119982, hmem, hvol⟩ := hcov F n G N hN (hint.trans hle')
    (fun a ha k => w697278 a (hG ▸ ha) k)
  refine ⟨L, hdisc, w119982, fun y hy => ?_, ?_⟩
  · obtain ⟨z, hz, rfl⟩ := hmem y hy
    exact ⟨z, hG ▸ hz, rfl⟩
  · have hloc := w156632 w709065 hfin w240005 w388012 hst hunit G hG o T ho G' hG'
    have hmono : (((w599833 F n).addSubgroupOf G').index : ℝ) ≤
        ((w599833 F n).addSubgroupOf G).index := by
      exact_mod_cast AddSubgroup.relIndex_le_of_le_right hle' w713276
    have hpos := ZLattice.covolume_pos L
    have hs := Real.exp_pos (∑ w ∈ T, o w)
    have key : ZLattice.covolume L * Real.exp (-∑ w ∈ T, o w) ≤
        Real.sqrt |(NumberField.discr F : ℝ)| ^ n :=
      (mul_le_mul_of_nonneg_left (hloc.trans hmono) hpos.le).trans hvol
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ hs] at key
    exact key

end w439130.w078010

end
