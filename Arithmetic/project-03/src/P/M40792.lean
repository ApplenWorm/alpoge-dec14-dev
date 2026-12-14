module
public import P.M80619

@[expose] public section

noncomputable section

namespace w439130.w611278.w681870.w042521

open CategoryTheory AlgebraicGeometry Limits

public theorem w777838 : w138085 := by
  intro L R _ _ _ _ _ A 𝒩 z h x
  haveI := w417296 𝒩
  have w333706 := IsFractionRing.injective R L
  obtain ⟨_, ⟨U, hU, rfl⟩, w453528, -⟩ :=
    𝒩.left.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ z) isOpen_univ
  let V := 𝒩.w630204 ⁻¹ᵁ U
  have hV : IsAffineOpen V := hU.preimage 𝒩.w630204
  haveI : Nonempty V := ⟨⟨_, h.mem_open U.isOpen w453528⟩⟩
  haveI := functionField_isFractionRing_of_isAffineOpen A.toOver.left V hV
  have hiso := isIso_pushoutSection_of_isAffineOpen 𝒩.isPullback (US := ⊤)
    (UT := Spec.map (CommRingCat.ofHom (algebraMap R L)) ⁻¹ᵁ ⊤) (UX := U) (UY := V)
    le_rfl (by simp) (by simp [V]) (isAffineOpen_top _) (by simpa using isAffineOpen_top _) hU
  have hpo := (isIso_pushoutSection_iff ..).mp hiso
  let w971688 : CommRingCat.of R ⟶ Γ(𝒩.left, U) := (Scheme.ΓSpecIso (.of R)).inv ≫ 𝒩.hom.appLE ⊤ U (by simp)
  let fL : CommRingCat.of L ⟶ Γ(A.toOver.left, V) :=
    (Scheme.ΓSpecIso (.of L)).inv ≫ A.toOver.hom.appLE (Spec.map (CommRingCat.ofHom (algebraMap R L)) ⁻¹ᵁ ⊤) V
      (by simp)
  have w623579 : IsPushout w971688 (CommRingCat.ofHom (algebraMap R L)) (𝒩.w630204.app U) fL :=
    hpo.of_iso (Scheme.ΓSpecIso _) (Iso.refl _) (Scheme.ΓSpecIso _) (Iso.refl _) (by simp [w971688])
      (by
        rw [← Scheme.Hom.app_eq_appLE]
        exact Scheme.ΓSpecIso_naturality _)
      (by rw [Iso.refl_hom, Iso.refl_hom, Category.comp_id, Category.id_comp, Scheme.Hom.app_eq_appLE])
      (by simp [fL])
  letI : Algebra R Γ(𝒩.left, U) := w971688.hom.toAlgebra
  letI : Algebra L Γ(A.toOver.left, V) := fL.hom.toAlgebra
  letI : Algebra Γ(𝒩.left, U) Γ(A.toOver.left, V) := (𝒩.w630204.app U).hom.toAlgebra
  letI : Algebra R Γ(A.toOver.left, V) := (w971688 ≫ 𝒩.w630204.app U).hom.toAlgebra
  haveI : IsScalarTower R Γ(𝒩.left, U) Γ(A.toOver.left, V) := .of_algebraMap_eq fun _ => rfl
  haveI : IsScalarTower R L Γ(A.toOver.left, V) :=
    .of_algebraMap_eq fun r => congrArg (fun f => f.hom r) w623579.w
  have hIP : Algebra.IsPushout R Γ(𝒩.left, U) L Γ(A.toOver.left, V) :=
    CommRingCat.isPushout_iff_isPushout.mp w623579
  haveI := (Algebra.isLocalization_iff_isPushout (nonZeroDivisors R) L).mpr hIP
  let ι := algebraMap Γ(A.toOver.left, V) A.v777681
  let j := (𝒩.w630204.app U).hom
  have hψ (s : Γ(𝒩.left, U)) : (w199089 𝒩 h).hom (𝒩.left.presheaf.germ U z w453528 s) = ι (j s) :=
    w503651 𝒩 h U w453528 s
  have hunit (r : R) (hr : r ∈ nonZeroDivisors R) : ι (j (algebraMap R Γ(𝒩.left, U) r)) ≠ 0 := by
    have e1 : j (algebraMap R Γ(𝒩.left, U) r) = algebraMap L Γ(A.toOver.left, V) (algebraMap R L r) :=
      congrArg (fun f => f.hom r) w623579.w
    rw [e1]
    intro h0
    have hinj : Function.Injective (ι.comp (algebraMap L Γ(A.toOver.left, V))) := RingHom.injective _
    exact nonZeroDivisors.ne_zero hr
      ((injective_iff_map_eq_zero _).mp w333706 _ ((injective_iff_map_eq_zero _).mp hinj _ h0))
  obtain ⟨⟨a, b⟩, hab⟩ := IsLocalization.surj (nonZeroDivisors Γ(A.toOver.left, V)) x
  obtain ⟨⟨a0, w845128⟩, ha⟩ :=
    IsLocalization.surj (Algebra.algebraMapSubmonoid Γ(𝒩.left, U) (nonZeroDivisors R)) a
  obtain ⟨⟨w277002, w841755⟩, hb⟩ :=
    IsLocalization.surj (Algebra.algebraMapSubmonoid Γ(𝒩.left, U) (nonZeroDivisors R)) (b : Γ(A.toOver.left, V))
  obtain ⟨w425014, hra, w960052⟩ := Submonoid.mem_map.mp w845128.2
  obtain ⟨w744003, w877478, hmb⟩ := Submonoid.mem_map.mp w841755.2
  have ha' : j a0 = a * j w845128 := ha.symm
  have hb' : j w277002 = b * j w841755 := hb.symm
  have w055743 : ι (b : Γ(A.toOver.left, V)) ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors b.2
  refine ⟨𝒩.left.presheaf.germ U z w453528 (a0 * w841755), 𝒩.left.presheaf.germ U z w453528 (w277002 * w845128), ?_, ?_⟩
  · rw [hψ, map_mul, hb', map_mul, map_mul, ← w960052, ← hmb]
    exact mul_ne_zero (mul_ne_zero w055743 (hunit w744003 w877478)) (hunit w425014 hra)
  · rw [hψ, hψ]
    simp only [map_mul]
    rw [hb', ha']
    simp only [map_mul]
    rw [← hab]
    ring

end w439130.w611278.w681870.w042521
