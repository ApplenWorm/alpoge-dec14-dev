import P.M42263

noncomputable section

namespace w439130.w285463



namespace w025514

open Polynomial
open scoped TensorProduct

variable {k K k' K' : Type} [Field k] [Field K] [Field k'] [Field K'] [Algebra k K]
  [Algebra k k'] [Algebra K K'] [Algebra k' K'] [Algebra k K'] [IsScalarTower k K K']
  [IsScalarTower k k' K']

theorem v406976 (φ : K) :
    Algebra.adjoin k' (algebraMap K K' '' w439130.w285463.v911682 k φ) ≤
      w439130.w285463.v911682 k' (algebraMap K K' φ) := by
  have hle : Algebra.adjoin k {φ} ≤ ((Algebra.adjoin k' {algebraMap K K' φ}).restrictScalars
      k).comap (IsScalarTower.toAlgHom k K K') :=
    Algebra.adjoin_le (Set.singleton_subset_iff.mpr (Algebra.subset_adjoin rfl))
  let ρ : Algebra.adjoin k {φ} →+* Algebra.adjoin k' {algebraMap K K' φ} :=
    ((algebraMap K K').comp (Algebra.adjoin k {φ}).val.toRingHom).codRestrict _
      fun a => hle a.2
  refine Algebra.adjoin_le ?_
  rintro _ ⟨g, hg, rfl⟩
  exact IsIntegral.map_of_comp_eq ρ (algebraMap K K') rfl hg

theorem w364122 [Algebra.IsPushout k K k' K'] (φ : K) (L : IntermediateField k k') :
    ∃ Φ : (Algebra.adjoin k {φ} ⊗[k] L) ⊗[Algebra.adjoin k {φ}] K →+* K',
      Function.Injective Φ ∧
      (∀ (a : Algebra.adjoin k {φ}) (l : L) (g : K), Φ ((a ⊗ₜ[k] l) ⊗ₜ[Algebra.adjoin k {φ}] g) =
        algebraMap K K' ((a : K) * g) * algebraMap k' K' (l : k')) ∧
      ∀ x0 : K ⊗[k] L, ∃ y, Φ y =
        Algebra.IsPushout.equiv k K k' K' (Algebra.TensorProduct.map (AlgHom.id K K) L.val x0) := by
  let A := Algebra.adjoin k {φ}
  let e := Algebra.IsPushout.equiv k K k' K'
  let c1 := Algebra.TensorProduct.comm A (A ⊗[k] L) K
  let c2 := Algebra.TensorProduct.cancelBaseChange k A K K L
  let w915672 := Algebra.TensorProduct.map (AlgHom.id K K) L.val
  have hc3 : Function.Injective w915672 := by
    have h : ⇑w915672 = LinearMap.lTensor K L.val.toLinearMap := by
      funext x
      induction x using TensorProduct.induction_on with
      | zero => simp
      | tmul a b => simp [w915672]
      | add x y hx hy => simp only [map_add, hx, hy]
    rw [h]
    exact Module.Flat.lTensor_preserves_injective_linearMap _ Subtype.val_injective
  refine ⟨(e : K ⊗[k] k' →+* K').comp ((w915672 : K ⊗[k] L →+* K ⊗[k] k').comp
      ((c2 : K ⊗[A] (A ⊗[k] L) →+* K ⊗[k] L).comp (c1 : _ →+* K ⊗[A] (A ⊗[k] L)))),
    e.injective.comp (hc3.comp (c2.injective.comp c1.injective)), ?_, ?_⟩
  · intro a l g
    change e (w915672 (c2 (c1 ((a ⊗ₜ[k] l) ⊗ₜ[A] g)))) = _
    rw [Algebra.TensorProduct.comm_tmul, Algebra.TensorProduct.cancelBaseChange_tmul,
      Algebra.TensorProduct.map_tmul, Algebra.IsPushout.equiv_tmul, Algebra.smul_def]
    rfl
  · intro x0
    refine ⟨c1.symm (c2.symm x0), ?_⟩
    simp only [RingHom.comp_apply, RingHom.coe_coe, AlgEquiv.apply_symm_apply]
    rfl

omit [Algebra k K'] [IsScalarTower k K K'] [IsScalarTower k k' K'] in
theorem v797687 (φ : K) (L : IntermediateField k k')
    (Φ : (Algebra.adjoin k {φ} ⊗[k] L) ⊗[Algebra.adjoin k {φ}] K →+* K')
    (hΦ : ∀ (a : Algebra.adjoin k {φ}) (l : L) (g : K),
      Φ ((a ⊗ₜ[k] l) ⊗ₜ[Algebra.adjoin k {φ}] g) =
        algebraMap K K' ((a : K) * g) * algebraMap k' K' (l : k'))
    (z : (Algebra.adjoin k {φ} ⊗[k] L) ⊗[Algebra.adjoin k {φ}]
      integralClosure (Algebra.adjoin k {φ}) K) :
    Φ (Algebra.TensorProduct.map (AlgHom.id (Algebra.adjoin k {φ} ⊗[k] L)
      (Algebra.adjoin k {φ} ⊗[k] L)) (integralClosure (Algebra.adjoin k {φ}) K).val z) ∈
      Algebra.adjoin k' (algebraMap K K' '' w439130.w285463.v911682 k φ) := by
  induction z using TensorProduct.induction_on with
  | zero => rw [map_zero, Φ.map_zero]; exact zero_mem _
  | add a b ha hb => rw [map_add, Φ.map_add]; exact add_mem ha hb
  | tmul s c =>
    rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
    induction s using TensorProduct.induction_on with
    | zero => rw [TensorProduct.zero_tmul, Φ.map_zero]; exact zero_mem _
    | add a b ha hb => rw [TensorProduct.add_tmul, Φ.map_add]; exact add_mem ha hb
    | tmul a l =>
      rw [hΦ, RingHom.map_mul (algebraMap K K')]
      refine mul_mem (mul_mem ?_ ?_) (Subalgebra.algebraMap_mem _ _)
      · exact Algebra.subset_adjoin ⟨a, isIntegral_algebraMap (x := a), rfl⟩
      · exact Algebra.subset_adjoin ⟨c, c.2, rfl⟩

theorem v544553 [PerfectField k] [Algebra.IsAlgebraic k k'] [Algebra.IsPushout k K k' K']
    (φ : K) (f : K') (hf : f ∈ w439130.w285463.v911682 k' (algebraMap K K' φ)) :
    f ∈ Algebra.adjoin k' (algebraMap K K' '' w439130.w285463.v911682 k φ) := by
  classical
  let A := Algebra.adjoin k {φ}
  let A' := Algebra.adjoin k' {algebraMap K K' φ}
  obtain ⟨w042989, hF0⟩ := TensorProduct.exists_finset ((Algebra.IsPushout.equiv k K k' K').symm f)
  obtain ⟨p, w527694, hp⟩ : IsIntegral A' f := hf
  have hq : ∀ i, ∃ q : k'[X], aeval (algebraMap K K' φ) q = (p.coeff i : K') := by
    intro i
    have h : (p.coeff i : K') ∈ (aeval (R := k') (algebraMap K K' φ)).range := by
      rw [← Algebra.adjoin_singleton_eq_range_aeval]
      exact (p.coeff i).2
    exact h
  choose q hq using hq
  let E : Finset k' := w042989.image Prod.snd ∪
    (Finset.range (p.natDegree + 1)).biUnion fun i => (q i).support.image (q i).coeff
  let L := IntermediateField.adjoin k (E : Set k')
  have hE : ∀ x ∈ E, x ∈ L := fun x hx => IntermediateField.subset_adjoin k _ hx
  have : FiniteDimensional k L := IntermediateField.finiteDimensional_adjoin
    fun x _ => Algebra.IsIntegral.isIntegral x
  have : Algebra.IsSeparable k L := Algebra.IsAlgebraic.isSeparable_of_perfectField
  have : Algebra.Etale k L := ⟨Algebra.FormallyEtale.of_isSeparable k L,
    Algebra.FinitePresentation.of_finiteType.mp inferInstance⟩
  have : Algebra.Smooth A (A ⊗[k] L) := Algebra.Smooth.baseChange k L A
  obtain ⟨Φ, w334834, hΦ, hrange⟩ := w364122 (K' := K') φ L
  let x0 : K ⊗[k] L := ∑ i ∈ w042989.attach, i.1.1 ⊗ₜ[k] (⟨i.1.2, hE _
    (Finset.mem_union_left _ (Finset.mem_image_of_mem _ i.2))⟩ : L)
  obtain ⟨y, hy⟩ := hrange x0
  replace hy : Φ y = f := by
    rw [hy, ← AlgEquiv.apply_symm_apply (Algebra.IsPushout.equiv k K k' K') f, hF0]
    congr 1
    simp only [x0, map_sum, Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
    exact Finset.sum_attach w042989 (fun i => i.1 ⊗ₜ[k] i.2)
  let ψ : A ⊗[k] L →+* K' := Φ.comp (algebraMap (A ⊗[k] L) ((A ⊗[k] L) ⊗[A] K))
  have hψ : ∀ (a : A) (l : L), ψ (a ⊗ₜ[k] l) = algebraMap K K' a * algebraMap k' K' l := by
    intro a l
    simp only [ψ, RingHom.comp_apply, Algebra.TensorProduct.algebraMap_apply,
      Algebra.algebraMap_self, RingHom.id_apply]
    exact (hΦ a l 1).trans (by rw [mul_one])
  have hr : ∀ i ≤ p.natDegree, ∃ r : L[X], r.map (algebraMap L k') = q i := by
    intro i hi
    rw [← Polynomial.mem_lifts, Polynomial.lifts_iff_coeff_lifts]
    intro n
    by_cases hn : n ∈ (q i).support
    · exact ⟨⟨_, hE _ (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨i, Finset.mem_range.mpr (Nat.lt_succ_of_le hi), Finset.mem_image_of_mem _ hn⟩))⟩, rfl⟩
    · rw [Polynomial.notMem_support_iff.mp hn]
      exact ⟨0, map_zero _⟩
  have hlift : p.map (algebraMap A' K') ∈ Polynomial.lifts ψ := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro i
    rw [Polynomial.coeff_map]
    by_cases hi : i ≤ p.natDegree
    · obtain ⟨r, hr⟩ := hr i hi
      refine ⟨Polynomial.eval₂ (Algebra.TensorProduct.includeRight :
        L →ₐ[k] A ⊗[k] L).toRingHom (((⟨φ, Algebra.subset_adjoin rfl⟩ : A)) ⊗ₜ[k] (1 : L)) r, ?_⟩
      have h1 : ψ.comp (Algebra.TensorProduct.includeRight : L →ₐ[k] A ⊗[k] L).toRingHom =
          (algebraMap k' K').comp (algebraMap L k') := by
        ext l
        simp [hψ]
      rw [Polynomial.hom_eval₂, h1, hψ, ← Polynomial.eval₂_map, hr]
      simp [← Polynomial.aeval_def, hq i]
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (not_le.mp hi), map_zero]
      exact ⟨0, map_zero _⟩
  obtain ⟨Q, w458528, -, w544475⟩ := Polynomial.lifts_and_degree_eq_and_monic hlift (w527694.map _)
  have w110784 : IsIntegral (A ⊗[k] L) y := by
    refine ⟨Q, w544475, w334834 ?_⟩
    rw [Polynomial.hom_eval₂, map_zero, hy]
    change Polynomial.eval₂ ψ f Q = 0
    rw [Polynomial.eval₂_eq_eval_map, w458528, Polynomial.eval_map]
    exact hp
  obtain ⟨z, hz⟩ := (TensorProduct.toIntegralClosure_bijective_of_smooth (R := A)
    (S := A ⊗[k] L) (B := K)).2 ⟨y, w110784⟩
  have hz' : Algebra.TensorProduct.map (AlgHom.id (A ⊗[k] L) (A ⊗[k] L))
      (integralClosure A K).val z = y := by
    simpa [TensorProduct.toIntegralClosure] using congrArg Subtype.val hz
  rw [← hy, ← hz']
  exact v797687 φ L Φ hΦ z

end w025514

theorem w025514 : w436971 := by
  intro G k K k' K' _ _ _ _ _ _ _ _ _ _ _ _ hK halg hadj φ _
  have := halg
  have : Algebra.IsPushout k K k' K' := (G.w721304 k K k' K' hK halg hadj).1
  exact le_antisymm (fun f hf => w025514.v544553 φ f hf)
    (w025514.v406976 φ)

end w439130.w285463
