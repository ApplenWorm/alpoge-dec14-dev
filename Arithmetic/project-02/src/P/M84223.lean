import P.M58238

noncomputable section

namespace w439130.w285463.v861911



namespace w553702
open CategoryTheory AlgebraicGeometry Topology TopologicalSpace

theorem w821293 {X : Type} [TopologicalSpace X] [ConnectedSpace X]
    (h : ∀ x : X, ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ IsIrreducible V) :
    IrreducibleSpace X := by
  obtain ⟨x₀⟩ := ‹ConnectedSpace X›.toNonempty
  obtain ⟨V₀, w399995, hx₀, w846249⟩ := h x₀
  have hopen : IsOpen (_root_.closure V₀) := by
    rw [isOpen_iff_forall_mem_open]
    intro y hy
    obtain ⟨V, hVo, hyV, hV⟩ := h y
    refine ⟨V, ?_, hVo, hyV⟩
    have w713276 : (V ∩ V₀).Nonempty := mem_closure_iff.mp hy V hVo hyV
    exact (subset_closure_inter_of_isPreirreducible_of_isOpen hV.isPreirreducible w399995
      w713276).trans
      (closure_mono Set.inter_subset_right)
  have huniv : _root_.closure V₀ = Set.univ :=
    (isClopen_iff.mp ⟨isClosed_closure, hopen⟩).resolve_left
      (Set.Nonempty.ne_empty ⟨x₀, subset_closure hx₀⟩)
  have h2 : IsIrreducible (Set.univ : Set X) := huniv ▸ w846249.closure
  exact (irreducibleSpace_def X).mpr h2

theorem w540284 {X : Scheme.{0}} (x : X)
    [IsDomain (X.presheaf.stalk x)] : IsIrreducible {y : X | y ⤳ x} := by
  rw [← Scheme.range_fromSpecStalk, ← Set.image_univ]
  exact (IrreducibleSpace.isIrreducible_univ _).image _
    (X.fromSpecStalk x).continuous.continuousOn

theorem w169799 {X : Scheme.{0}} (x : X) (hx : IsIrreducible {y : X | y ⤳ x})
    {Z : Set X} (w512847 : Z ∈ irreducibleComponents X) (w859824 : x ∈ Z) :
    Z = _root_.closure {y : X | y ⤳ x} := by
  obtain ⟨ζ, hζ⟩ := QuasiSober.sober w512847.prop (isClosed_of_mem_irreducibleComponents Z w512847)
  have hζ' : _root_.closure ({ζ} : Set X) = Z := hζ
  have w141934 : ζ ⤳ x := by rw [specializes_iff_mem_closure, hζ']; exact w859824
  have hsub : Z ⊆ _root_.closure {y : X | y ⤳ x} := by
    rw [← hζ']
    exact closure_mono (Set.singleton_subset_iff.mpr w141934)
  exact w512847.eq_of_subset hx.closure hsub

theorem w206828 {Y : Scheme.{0}} [IsNoetherian Y]
    (hY : ∀ y : Y, IsDomain (Y.presheaf.stalk y)) (y : Y) :
    ∃ V : Set Y, IsOpen V ∧ y ∈ V ∧ IsIrreducible V := by
  have hG := fun z : Y => @w540284 Y z (hY z)
  let V : Set Y := (⋃₀ (irreducibleComponents Y \ {irreducibleComponent y}))ᶜ
  have hVo : IsOpen V := by
    show IsOpen (⋃₀ (irreducibleComponents Y \ {irreducibleComponent y}))ᶜ
    rw [Set.sUnion_eq_biUnion, isOpen_compl_iff]
    exact NoetherianSpace.finite_irreducibleComponents.sdiff.isClosed_biUnion
      fun W hW ↦ isClosed_of_mem_irreducibleComponents W hW.1
  have w005232 : _root_.closure V = irreducibleComponent y :=
    closure_sUnion_irreducibleComponents_sdiff_singleton
      NoetherianSpace.finite_irreducibleComponents
      _ (irreducibleComponent_mem_irreducibleComponents y)
  refine ⟨V, hVo, ?_, isIrreducible_iff_closure.mp (w005232 ▸ isIrreducible_irreducibleComponent)⟩
  simp only [V, Set.mem_compl_iff, Set.mem_sUnion, not_exists, not_and]
  intro W hW w072924
  refine hW.2 ?_
  rw [Set.mem_singleton_iff, w169799 y (hG y) hW.1 w072924,
    w169799 y (hG y) (irreducibleComponent_mem_irreducibleComponents y)
      mem_irreducibleComponent]

theorem w335038 {X : Scheme.{0}} [IsLocallyNoetherian X]
    (hX : ∀ x : X, IsDomain (X.presheaf.stalk x)) (x : X) :
    ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ IsIrreducible V := by
  obtain ⟨_, ⟨U₀, hU, rfl⟩, hxU, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  let U : X.Opens := U₀
  have : IsAffine U := hU
  have : IsNoetherian U := { }
  have hdom : ∀ y : U, IsDomain (U.toScheme.presheaf.stalk y) := fun y =>
    have := hX y.1
    Function.Injective.isDomain (U.stalkIso y).commRingCatIsoToRingEquiv.toRingHom
      (U.stalkIso y).commRingCatIsoToRingEquiv.injective
  obtain ⟨V, hVo, hxV, hV⟩ :=
    w206828 (Y := Scheme.Opens.toScheme U) hdom ⟨x, hxU⟩
  refine ⟨U.ι '' V, U.ι.isOpenEmbedding.isOpenMap V hVo, ⟨_, hxV, rfl⟩, ?_⟩
  exact hV.image _ U.ι.continuous.continuousOn

theorem w569697 (hL : w215908) {Z : Scheme.{0}} {K : Type} [Field K]
    (g : Z ⟶ Spec (.of K)) [SmoothOfRelativeDimension 1 g] (z : Z) :
    IsDomain (Z.presheaf.stalk z) := by
  obtain ⟨U, -, V, hV, hzV, e, hs⟩ :=
    SmoothOfRelativeDimension.exists_isStandardSmoothOfRelativeDimension (n := 1) (f := g) z
  have w292569 : U = ⊤ := by
    refine eq_top_iff.mpr fun p _ => ?_
    have : g z ∈ U := e hzV
    rwa [Subsingleton.elim p (g z)]
  subst w292569
  have w291879 : IsField Γ(Spec (.of K), ⊤) :=
    MulEquiv.isField (Field.toIsField K)
      (Scheme.ΓSpecIso (.of K)).commRingCatIsoToRingEquiv.toMulEquiv
  let : Field Γ(Spec (.of K), ⊤) := w291879.toField
  let : Algebra Γ(Spec (.of K), ⊤) Γ(Z, V) := (g.appLE ⊤ V e).hom.toAlgebra
  have h1 : Algebra.IsStandardSmoothOfRelativeDimension 1 Γ(Spec (.of K), ⊤) Γ(Z, V) := hs
  set p := (hV.primeIdealOf ⟨z, hzV⟩).asIdeal
  have := hL Γ(Spec (.of K), ⊤) Γ(Z, V) h1 p
  let := TopCat.Presheaf.algebra_section_stalk Z.presheaf (U := V) ⟨z, hzV⟩
  have := hV.isLocalization_stalk ⟨z, hzV⟩
  let φ := IsLocalization.algEquiv p.primeCompl (Z.presheaf.stalk z) (Localization.AtPrime p)
  exact Function.Injective.isDomain φ.toRingEquiv.toRingHom φ.injective

theorem v044035 (hL : w215908) : w477504 := by
  intro X T π _ _
  refine ⟨fun K _ y Z fst snd h => ?_⟩
  have : ConnectedSpace Z :=
    GeometricallyConnected.geometrically_connectedSpace (f := π) y fst snd h
  have : SmoothOfRelativeDimension 1 snd :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback h ‹_›
  have : Smooth snd := SmoothOfRelativeDimension.smooth (n := 1) (f := snd)
  have : IsLocallyNoetherian Z := LocallyOfFiniteType.isLocallyNoetherian snd
  have hdom := fun z => w569697 hL snd z
  have : ∀ z : Z, _root_.IsReduced (Z.presheaf.stalk z) := fun z =>
    have := hdom z; inferInstance
  have : IsReduced Z := isReduced_of_isReduced_stalk Z
  have : IrreducibleSpace Z := w821293 (w335038 hdom)
  exact isIntegral_of_irreducibleSpace_of_isReduced Z

end w553702


theorem w553702 : w908375 := by
  exact fun _ hL => w553702.v044035 hL

end w439130.w285463.v861911
