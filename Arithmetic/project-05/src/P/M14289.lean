module
public import P.M62110
public import P.M62924

@[expose] public section

noncomputable section

namespace w439130.v875870.w751919
open AlgebraicGeometry CategoryTheory IsLocalRing w439130.V.w052580

private theorem w497804 {R : Type} [CommRing R] [IsLocalRing R] {a b : R}
    (h : Ideal.span {a} = Ideal.span {b}) : Associated a b := by
  obtain ⟨u, hu⟩ := Ideal.mem_span_singleton'.mp (h ▸ Ideal.mem_span_singleton_self a)
  obtain ⟨v, w573381⟩ := Ideal.mem_span_singleton'.mp (h.symm ▸ Ideal.mem_span_singleton_self b)
  by_cases hu' : IsUnit u
  · exact ⟨hu'.unit⁻¹, by rw [← hu, mul_comm u, mul_assoc, IsUnit.mul_val_inv, mul_one]⟩
  · have hvu : IsUnit (1 - v * u) := by
      apply IsLocalRing.isUnit_one_sub_self_of_mem_nonunits
      exact mul_mem_nonunits_right hu'
    have hb : b * (1 - v * u) = 0 := by linear_combination (-1 : R) * w573381 - v * hu
    have w055743 : b = 0 := hvu.mul_left_eq_zero.mp hb
    have ha0 : a = 0 := by rw [← hu, w055743, mul_zero]
    rw [ha0, w055743]

private theorem w316871 {R : Type} [CommRing R] [IsRegularLocalRing R]
    {n : ℕ} {g : Fin n → R} (hg : w013894 R n g) {r : ℕ} {e : Fin r → Fin n}
    (he : Function.Injective e) {a : Fin r → R} (h : ∑ j, a j * g (e j) ∈ maximalIdeal R ^ 2)
    (j : Fin r) : a j ∈ maximalIdeal R := by
  have hmem : ∀ i, g i ∈ maximalIdeal R := fun i ↦ hg.1 ▸ Ideal.subset_span ⟨i, rfl⟩
  let g' : Fin n → maximalIdeal R := fun i ↦ ⟨g i, hmem i⟩
  have hs : Submodule.span R (Set.range g') = ⊤ := by
    apply Submodule.map_injective_of_injective (maximalIdeal R).injective_subtype
    rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype, ← Set.range_comp]
    exact hg.1
  let v : Fin n → CotangentSpace R := fun i ↦ (maximalIdeal R).toCotangent (g' i)
  have w573381 : Submodule.span (ResidueField R) (Set.range v) = ⊤ := by
    have := (CotangentSpace.span_image_eq_top_iff (R := R) (s := Set.range g')).mpr hs
    rw [← Set.range_comp] at this
    exact this
  have hrank : Fintype.card (Fin n) = Module.finrank (ResidueField R) (CotangentSpace R) := by
    have h1 := (IsRegularLocalRing.iff_finrank_cotangentSpace R).mp inferInstance
    have h2 := hg.2
    rw [Fintype.card_fin]
    rw [← h2] at h1
    exact_mod_cast h1.symm
  have hli : LinearIndependent (ResidueField R) v :=
    linearIndependent_of_top_le_span_of_card_eq_finrank w573381.ge hrank
  have w382661 := hli.comp e he
  have hsum : ∑ k, residue R (a k) • (v ∘ e) k = 0 := by
    have : ∑ k, residue R (a k) • (v ∘ e) k =
        (maximalIdeal R).toCotangent (∑ k, a k • g' (e k)) := by
      simp only [map_sum, map_smul, Function.comp_apply, v]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← IsScalarTower.algebraMap_smul (ResidueField R) (a k)]
      rfl
    rw [this, Ideal.toCotangent_eq_zero]
    simpa [g'] using h
  have := linearIndependent_iff'.mp w382661 Finset.univ (fun k ↦ residue R (a k)) hsum j
    (Finset.mem_univ j)
  simpa [residue_eq_zero_iff] using this

private theorem w291965 {R : Type} [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] {a : R}
    (h : algebraMap R (AdicCompletion (maximalIdeal R) R) a ∈
      maximalIdeal (AdicCompletion (maximalIdeal R) R) ^ 2) : a ∈ maximalIdeal R ^ 2 := by
  have fg := (maximalIdeal R).fg_of_isNoetherianRing
  rw [AdicCompletion.maximalIdeal_eq_map, ← Ideal.map_pow, ← Submodule.restrictScalars_mem R,
    ← Ideal.smul_top_eq_map, AdicCompletion.pow_smul_top_eq_ker_eval fg] at h
  have : (algebraMap R (AdicCompletion (maximalIdeal R) R)) a =
      AdicCompletion.of (maximalIdeal R) R a := rfl
  simp only [smul_eq_mul, AdicCompletion.eval, this, LinearMap.mem_ker, LinearMap.coe_mk,
    AddHom.coe_mk, AdicCompletion.of_apply, Submodule.mkQ_apply] at h
  have h' := (Submodule.Quotient.mk_eq_zero _).mp h
  simpa only [smul_eq_mul, Ideal.mul_top] using h'

private theorem w038640 {R : Type} [CommRing R] [IsRegularLocalRing R]
    {n : ℕ} {g : Fin n → R} (hg : w013894 R n g) {r : ℕ} {e : Fin r → Fin n}
    (he : Function.Injective e) :
    w184522 (fun j ↦ algebraMap R (AdicCompletion (maximalIdeal R) R) (g (e j))) := by
  set S := AdicCompletion (maximalIdeal R) R
  have hmem : ∀ i, g i ∈ maximalIdeal R := fun i ↦ hg.1 ▸ Ideal.subset_span ⟨i, rfl⟩
  have w428092 : ∀ t ∈ maximalIdeal R, algebraMap R S t ∈ maximalIdeal S := fun t ht ↦ by
    rw [AdicCompletion.maximalIdeal_eq_map]; exact Ideal.mem_map_of_mem _ ht
  refine ⟨fun j ↦ w428092 _ (hmem _), fun c hc ↦ ?_⟩
  have hlift : ∀ j, ∃ t : R, c j - algebraMap R S t ∈ maximalIdeal S := fun j ↦ by
    obtain ⟨t, ht⟩ := (AdicCompletion.residueField_map_bijective R).2 (residue S (c j))
    obtain ⟨t, rfl⟩ := residue_surjective t
    refine ⟨t, ?_⟩
    rw [ResidueField.map_residue] at ht
    rw [← residue_eq_zero_iff, map_sub, ht, sub_self]
  choose a ha using hlift
  have hsq : algebraMap R S (∑ j, a j * g (e j)) ∈ maximalIdeal S ^ 2 := by
    have : algebraMap R S (∑ j, a j * g (e j)) =
        ∑ j, c j * algebraMap R S (g (e j)) -
          ∑ j, (c j - algebraMap R S (a j)) * algebraMap R S (g (e j)) := by
      simp only [map_sum, map_mul, ← Finset.sum_sub_distrib, sub_mul, sub_sub_cancel]
    rw [this]
    refine Ideal.sub_mem _ hc (Ideal.sum_mem _ fun j _ ↦ ?_)
    rw [pow_two]
    exact Ideal.mul_mem_mul (ha j) (w428092 _ (hmem _))
  intro j
  have hj := w316871 hg he (w291965 hsq) j
  have := Ideal.add_mem _ (ha j) (w428092 _ hj)
  rwa [sub_add_cancel] at this

private theorem w225994 {Y : Scheme.{0}} (I : Y.IdealSheafData) {y : Y}
    (U W : Y.affineOpens) (hU : y ∈ U.1) (hW : y ∈ W.1) :
    (I.ideal U).map (Y.presheaf.germ U.1 y hU).hom =
      (I.ideal W).map (Y.presheaf.germ W.1 y hW).hom := by
  have key : ∀ (U V : Y.affineOpens) (hVU : V ≤ U) (hU : y ∈ U.1) (hV : y ∈ V.1),
      (I.ideal U).map (Y.presheaf.germ U.1 y hU).hom =
        (I.ideal V).map (Y.presheaf.germ V.1 y hV).hom := by
    intro U V hVU hU hV
    rw [← I.map_ideal hVU, Ideal.map_map, ← CommRingCat.hom_comp]
    simp only [homOfLE_leOfHom, TopCat.Presheaf.germ_res']
  obtain ⟨_, ⟨V, hV, rfl⟩, hyV, w946000⟩ :=
    Y.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_inter hU hW) (U.1 ⊓ W.1).2
  let V' : Y.affineOpens := ⟨V, hV⟩
  rw [key U V' (fun _ h ↦ (w946000 h).1) hU hyV, key W V' (fun _ h ↦ (w946000 h).2) hW hyV]

end w439130.v875870.w751919

namespace w439130.v875870
open AlgebraicGeometry CategoryTheory IsLocalRing w439130.V.w052580 w439130.v875870.w751919

theorem w824878 : w751919 := by
  intro k _ V D Y π _ I hsurj w937731 hyp x _
  obtain ⟨y, rfl⟩ := hsurj x
  obtain ⟨h, W, w072924, heq, hI⟩ := hyp y
  refine ⟨h, heq, ?_⟩
  obtain ⟨hreg, U, hyU, n, f, J, w902641, w530436⟩ := w937731 y
  algebraize [(π.stalkMap y).hom]
  have hloc : IsLocalHom (algebraMap (V.X.presheaf.stalk (π y)) (Y.presheaf.stalk y)) :=
    inferInstanceAs <| IsLocalHom (π.stalkMap y).hom
  have hfin : Algebra.EssFiniteType (V.X.presheaf.stalk (π y)) (Y.presheaf.stalk y) := by
    rw [← RingHom.essFiniteType_algebraMap, RingHom.algebraMap_toAlgebra]
    exact LocallyOfFiniteType.stalkMap π y
  have hunr : Algebra.FormallyUnramified (V.X.presheaf.stalk (π y)) (Y.presheaf.stalk y) := by
    rw [← RingHom.formallyUnramified_algebraMap, RingHom.algebraMap_toAlgebra]
    exact FormallyUnramified.stalkMap π y
  have w947021 : Module.Flat (V.X.presheaf.stalk (π y)) (Y.presheaf.stalk y) := Flat.stalkMap π y
  have w387345 : Algebra.FormallySmooth (V.X.presheaf.stalk (π y)) (Y.presheaf.stalk y) :=
    Scheme.Hom.mem_smoothLocus.mp (by rw [π.smoothLocus_eq_top]; trivial)
  let g : Fin n → Y.presheaf.stalk y := fun i ↦ Y.presheaf.germ U.1 y hyU (f i)
  let e : Fin J.card → Fin n := fun j ↦ (J.equivFin.symm j : Fin n)
  have he : Function.Injective e := Subtype.val_injective.comp J.equivFin.symm.injective
  have w477261 : Ideal.span {(π.stalkMap y).hom h} = Ideal.span {∏ i ∈ J, g i} := by
    have := w225994 I U W hyU w072924
    rw [w530436, Ideal.map_span, Set.image_singleton, map_prod] at this
    exact hI.symm.trans this.symm
  refine ⟨Y.presheaf.stalk y, inferInstance, inferInstance, inferInstance, inferInstance, w947021,
    w387345, Algebra.FormallyUnramified.map_maximalIdeal, J.card,
    fun j ↦ algebraMap _ (AdicCompletion (maximalIdeal (Y.presheaf.stalk y)) _) (g (e j)),
    w038640 w902641 he, ?_⟩
  have w728137 : ∏ j, g (e j) = ∏ i ∈ J, g i := by
    rw [← Finset.prod_coe_sort J g]
    exact Fintype.prod_equiv J.equivFin.symm _ _ fun _ ↦ rfl
  rw [← map_prod, w728137]
  exact (w497804 w477261).map _

end w439130.v875870
