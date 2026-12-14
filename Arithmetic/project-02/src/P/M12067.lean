import P.M25736

noncomputable section

namespace w439130.w893729.Scheme

open Module w902588 IntermediateField NumberField w848704 w285463 KaehlerDifferential AlgebraicGeometry
open scoped Classical TensorProduct

namespace w441846

open CategoryTheory

theorem v093008 {K : Type} [Field K] (W : ValuationSubring K) {x : K} (hx : x ≠ 0) :
    W.valuation x = 1 ↔ x ∈ W ∧ x⁻¹ ∈ W := by
  rw [← W.valuation_le_one_iff, ← W.valuation_le_one_iff, map_inv₀]
  have h0 : W.valuation x ≠ 0 := (Valuation.ne_zero_iff _).mpr hx
  constructor
  · intro h; simp [h]
  · rintro ⟨h1, h2⟩
    exact le_antisymm h1 ((inv_le_one₀ (zero_lt_iff.mpr h0)).mp h2)

def v054334 {F : Type} [Field F] {O : ValuationSubring F} {𝒳 : Scheme.{0}} (t : 𝒳 ⟶ Spec (.of O))
    (U : 𝒳.Opens) : O →+* Γ(𝒳, U) :=
  ((Scheme.ΓSpecIso (.of O)).inv ≫ t.appLE ⊤ U (by simp)).hom

theorem w161832 {F : Type} [Field F] {O : ValuationSubring F} {𝒳 : Scheme.{0}} [IsIntegral 𝒳]
    (t : 𝒳 ⟶ Spec (.of O)) (U : 𝒳.Opens) (h : genericPoint 𝒳 ∈ U) (a : O) :
    (𝒳.presheaf.germ U _ h).hom (v054334 t U a) = v996365 t a := by
  simp only [v054334, v996365, Scheme.Hom.appTop]
  exact TopCat.Presheaf.germ_res_apply _ _ _ _ _

theorem w971532 {F : Type} [Field F] {O : ValuationSubring F} {𝒳 : Scheme.{0}}
    (t : 𝒳 ⟶ Spec (.of O)) (U : 𝒳.Opens) (hU : IsAffineOpen U) :
    Spec.map (CommRingCat.ofHom (v054334 t U)) = hU.fromSpec ≫ t := by
  rw [← IsAffineOpen.SpecMap_appLE_fromSpec t (isAffineOpen_top _) hU (by simp),
    IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec]
  simp [v054334]

theorem w434749 {F : Type} [Field F] {O : ValuationSubring F} {𝒳 : Scheme.{0}}
    (t : 𝒳 ⟶ Spec (.of O)) [LocallyOfFiniteType t] (U : 𝒳.Opens) (hU : IsAffineOpen U) :
    (v054334 t U).FiniteType := by
  have h := HasRingHomProperty.appLE @LocallyOfFiniteType t ‹_›
    ⟨⊤, isAffineOpen_top _⟩ ⟨U, hU⟩ (by simp)
  exact RingHom.FiniteType.comp h (RingHom.FiniteType.of_surjective _
    (Scheme.ΓSpecIso (.of O)).commRingCatIsoToRingEquiv.symm.surjective)

theorem w805727 {F : Type} [Field F] {O : ValuationSubring F} {𝒳 : Scheme.{0}}
    (t : 𝒳 ⟶ Spec (.of O)) (w418967 : GeometricallyReduced t) (U : 𝒳.Opens) (hU : IsAffineOpen U)
    (k : Type) [Field k] [Algebra O k] :
    letI : Algebra O Γ(𝒳, U) := (v054334 t U).toAlgebra
    _root_.IsReduced (Γ(𝒳, U) ⊗[O] k) := by
  let : Algebra O Γ(𝒳, U) := (v054334 t U).toAlgebra
  let y : Spec (.of k) ⟶ Spec (.of O) := Spec.map (CommRingCat.ofHom (algebraMap O k))
  have h1 : IsReduced (Limits.pullback t y) :=
    w418967.geometrically_isReduced y _ _ (IsPullback.of_hasPullback _ _)
  have h2 : IsReduced (Limits.pullback hU.fromSpec (Limits.pullback.fst t y)) :=
    isReduced_of_isOpenImmersion (Limits.pullback.snd _ _)
  have h3 : IsReduced (Limits.pullback (hU.fromSpec ≫ t) y) :=
    isReduced_of_isOpenImmersion (Limits.pullbackRightPullbackFstIso t y hU.fromSpec).inv
  have hs : Spec.map (CommRingCat.ofHom (algebraMap O Γ(𝒳, U))) = hU.fromSpec ≫ t :=
    w971532 t U hU
  have h4 : IsReduced
      (Limits.pullback (Spec.map (CommRingCat.ofHom (algebraMap O Γ(𝒳, U)))) y) :=
    isReduced_of_isOpenImmersion (Limits.pullback.congrHom hs rfl).hom
  have h5 : IsReduced (Spec (.of (Γ(𝒳, U) ⊗[O] k))) :=
    isReduced_of_isOpenImmersion (pullbackSpecIso O Γ(𝒳, U) k).inv
  exact (affine_isReduced_iff _).mp h5

end w441846


theorem w441846 : w161242 := by
  intro w537204 F _ C O _ 𝒳 _ t _ i e U w418967 hc hloc hrange hU hη
  have hUne : Nonempty U := ⟨⟨_, hη⟩⟩
  let : Algebra O Γ(𝒳, U) := (w441846.v054334 t U).toAlgebra
  let γ : Γ(𝒳, U) →+* C.field := e.toRingHom.comp (𝒳.presheaf.germ U _ hη).hom
  have w652225 : Function.Injective γ :=
    e.injective.comp (germ_injective_of_isIntegral 𝒳 _ hη)
  have w435074 : ∀ a : O, γ (w441846.v054334 t U a) = algebraMap O C.field a := fun a => by
    simp only [γ, RingHom.comp_apply, w441846.w161832]
    exact hc a
  let ψ : Γ(𝒳, U) →ₐ[O] C.field := { γ with commutes' := w435074 }
  have hB : (ψ.range : Set C.field) = e '' v124024 U := by
    ext f
    constructor
    · rintro ⟨a, rfl⟩
      exact ⟨_, ⟨hη, a, rfl⟩, rfl⟩
    · rintro ⟨g, ⟨h, a, rfl⟩, rfl⟩
      exact ⟨a, rfl⟩
  obtain ⟨hS1, hS2, w890022⟩ := w537204.sections O 𝒳 t U hη
  obtain ⟨w578794, w224482⟩ := w890022 hU
  obtain ⟨-, eL, w842380⟩ := w537204.w345368 F C
  have w076920 : ∀ a : O, a ≠ 0 → v996365 t a ≠ 0 := fun a ha h0 => by
    have := hc a
    rw [h0, map_zero, eq_comm, map_eq_zero_iff _ (algebraMap F C.field).injective] at this
    exact ha (Subtype.ext this)
  have hmem : ∀ x f, f ∈ (eL x).1 ↔ e.symm f ∈ w461946 (i x) := fun x f => by
    rw [← hloc x, e.apply_symm_apply]
    show f ∈ (eL x).1.toSubring ↔ _
    rw [(w842380 x).1]
  have w434634 : ∀ x, i x ∈ U → (ψ.range : Set C.field) ⊆ (eL x).1 := fun x hx b hb => by
    rw [hB] at hb
    obtain ⟨s, hs, rfl⟩ := hb
    exact (hmem x _).mpr (by rw [e.symm_apply_apply]; exact (hS2 s).mp hs (i x) hx)
  refine ⟨ψ.range, hB, ?_, ?_, ?_, ?_, ?_⟩
  · have : Algebra.FiniteType O Γ(𝒳, U) :=
      RingHom.finiteType_algebraMap.mp (w441846.w434749 t U hU)
    exact Algebra.FiniteType.of_surjective ψ.rangeRestrict ψ.rangeRestrict_surjective
  · have : FaithfulSMul ψ.range C.field :=
      (faithfulSMul_iff_algebraMap_injective _ _).mpr Subtype.val_injective
    have hfr := functionField_isFractionRing_of_isAffineOpen 𝒳 U hU
    refine IsFractionRing.of_field _ _ fun z => ?_
    obtain ⟨a, b, -, hab⟩ := IsFractionRing.div_surjective (A := Γ(𝒳, U)) (e.symm z)
    refine ⟨ψ.rangeRestrict a, ψ.rangeRestrict b, ?_⟩
    have : z = e (e.symm z) := (e.apply_symm_apply z).symm
    rw [this, ← hab, map_div₀]
    rfl
  · intro k _ _
    have w911673 := w441846.w805727 t w418967 U hU k
    let E : k ⊗[O] ψ.range ≃ₐ[O] Γ(𝒳, U) ⊗[O] k :=
      (Algebra.TensorProduct.congr AlgEquiv.refl (AlgEquiv.ofInjective ψ w652225).symm).trans
        (Algebra.TensorProduct.comm O k Γ(𝒳, U))
    exact isReduced_of_injective E.toAlgHom E.injective
  · intro h hh
    obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible O
    let g : Γ(𝒳, U) := w441846.v054334 t U ϖ
    have hVU : 𝒳.basicOpen g ≤ U := 𝒳.basicOpen_le g
    have w486733 : (𝒳.presheaf.germ U _ hη).hom g = v996365 t ϖ := w441846.w161832 t U hη ϖ
    have w442535 : genericPoint 𝒳 ∈ 𝒳.basicOpen g := by
      rw [Scheme.mem_basicOpen _ _ _ hη, w486733]
      exact isUnit_iff_ne_zero.mpr (w076920 ϖ hϖ.ne_zero)
    obtain ⟨hV1, hV2, -⟩ := w537204.sections O 𝒳 t _ w442535
    have hL := hU.isLocalization_basicOpen g
    have hres : ∀ a : Γ(𝒳, U), (𝒳.presheaf.germ _ _ w442535).hom
        (algebraMap Γ(𝒳, U) Γ(𝒳, 𝒳.basicOpen g) a) = (𝒳.presheaf.germ U _ hη).hom a :=
      fun a => TopCat.Presheaf.germ_res_apply _ _ _ _ _
    have w684189 : (v996365 t ϖ)⁻¹ ∈ v124024 (𝒳.basicOpen g) := by
      obtain ⟨u, hu⟩ := IsLocalization.Away.algebraMap_isUnit (S := Γ(𝒳, 𝒳.basicOpen g)) g
      refine ⟨w442535, (u⁻¹ : _ˣ).val, eq_inv_of_mul_eq_one_left ?_⟩
      rw [← w486733, ← hres, ← hu, ← map_mul, Units.inv_mul, map_one]
    have hyr : ∀ y ∈ 𝒳.basicOpen g, y ∈ Set.range i := fun y hy => hrange y fun a => by
      by_cases ha : a = 0
      · rw [ha, map_zero, inv_zero]; exact zero_mem _
      obtain ⟨n, u, rfl⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ha hϖ
      have hu : (v996365 t (u : O))⁻¹ = v996365 t ((u⁻¹ : Oˣ) : O) :=
        (eq_inv_of_mul_eq_one_left (by rw [← map_mul, Units.inv_mul, map_one])).symm
      rw [map_mul, map_pow, mul_inv, ← inv_pow, hu]
      exact mul_mem ((hV2 _).mp (hV1 _) y hy) (pow_mem ((hV2 _).mp w684189 y hy) n)
    have w223575 : e.symm h ∈ v124024 (𝒳.basicOpen g) := (hV2 _).mpr fun y hy => by
      obtain ⟨x, rfl⟩ := hyr y hy
      exact (hmem x h).mp (hh _ (eL x).2 (w434634 x (hVU hy)))
    obtain ⟨w449342, s, hs⟩ := w223575
    obtain ⟨⟨a, ⟨_, ⟨n, rfl⟩⟩⟩, hsa⟩ := IsLocalization.surj (Submonoid.powers g) s
    have key : (𝒳.presheaf.germ _ _ w442535).hom s * v996365 t ϖ ^ n =
        (𝒳.presheaf.germ U _ hη).hom a := by
      have := congrArg (𝒳.presheaf.germ _ _ w442535).hom hsa
      rw [map_mul, hres, hres, map_pow, w486733] at this
      exact this
    refine ⟨ϖ ^ n, pow_ne_zero n hϖ.ne_zero, a, ?_⟩
    show γ a = (ϖ ^ n) • h
    rw [Algebra.smul_def, map_pow]
    change e ((𝒳.presheaf.germ U _ hη).hom a) = _
    rw [← key, hs, map_mul, e.apply_symm_apply, map_pow, hc, mul_comm]
    rfl
  · intro W hW w739831 z hz
    let W' : ValuationSubring 𝒳.functionField := W.comap e.toRingHom
    have w074283 : v124024 U ⊆ W' := fun s hs => by
      show e s ∈ W
      apply w739831
      show e s ∈ (ψ.range : Set C.field)
      rw [hB]; exact ⟨s, hs, rfl⟩
    obtain ⟨y, hyU, w028397, w133394⟩ := w224482 W' w074283
    have hyr : y ∈ Set.range i := hrange y fun a => by
      by_cases ha : a = 0
      · rw [ha, map_zero, inv_zero]; exact zero_mem _
      apply w133394 _ ((hS2 _).mp (hS1 a) y hyU)
      rw [w441846.v093008 W' (w076920 a ha)]
      constructor
      · show e (v996365 t a) ∈ W
        rw [hc]; exact hW _
      · show e (v996365 t a)⁻¹ ∈ W
        rw [map_inv₀, hc, ← map_inv₀]; exact hW _
    obtain ⟨x, rfl⟩ := hyr
    have hVW : ∀ f ∈ (eL x).1, f ∈ W := fun f hf => by
      have := w028397 ((hmem x f).mp hf)
      simpa [W'] using this
    have hz' : z ∈ (eL x).1 := by
      rcases (eL x).1.mem_or_inv_mem z with h | h
      · exact h
      by_cases w333658 : z = 0
      · rw [w333658]; exact zero_mem _
      have w573381 : W'.valuation (e.symm z⁻¹) = 1 := by
        rw [w441846.v093008 W' (by simpa using w333658)]
        constructor
        · show e (e.symm z⁻¹) ∈ W
          simpa using hVW _ h
        · show e (e.symm z⁻¹)⁻¹ ∈ W
          simpa using hz
      have := w133394 _ ((hmem x _).mp h) w573381
      rw [hmem]; simpa using this
    obtain ⟨s, hs, hs0, w585401, w240261⟩ := w578794 (i x) hyU (e.symm z) ((hmem x z).mp hz')
    refine ⟨e s, ?_, by simpa using hs0, ?_, ?_⟩
    · show e s ∈ (ψ.range : Set C.field)
      rw [hB]; exact ⟨s, hs, rfl⟩
    · rw [← map_inv₀]
      exact hVW _ ((hmem x _).mpr (by simpa using w585401))
    · have : e s * z = e (s * e.symm z) := by simp
      show e s * z ∈ (ψ.range : Set C.field)
      rw [this, hB]; exact ⟨_, w240261, rfl⟩

end w439130.w893729.Scheme
