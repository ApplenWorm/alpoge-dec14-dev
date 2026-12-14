import Mathlib

open CategoryTheory AlgebraicGeometry TopologicalSpace

universe u

namespace AlgebraicGeometry.Scheme.Opens

theorem w933296 {X : Scheme.{u}} (U : X.Opens)
    (hU : IsClosed (U : Set X)) : IsClosedImmersion U.ι :=
  IsClosedImmersion.of_isPreimmersion U.ι (by rw [U.range_ι]; exact hU)

end AlgebraicGeometry.Scheme.Opens

namespace w947660

private theorem w927411 {X : Scheme} [IsReduced X]
    (C : X.Opens) (Z : Closeds X) (w512847 : (Z : Set X) = (C : Set X)) :
    ∃ e : (Scheme.IdealSheafData.vanishingIdeal Z).subscheme ≅ C.toScheme,
      e.hom ≫ C.ι = (Scheme.IdealSheafData.vanishingIdeal Z).subschemeι := by
  have w646953 : IsClosed (C : Set X) := by rw [← w512847]; exact Z.2
  have : IsClosedImmersion C.ι :=
    IsClosedImmersion.of_isPreimmersion C.ι (by rw [C.range_ι]; exact w646953)
  have w890093 : ((Scheme.Hom.ker C.ι).support : Set X) = (Z : Set X) := by
    rw [Scheme.Hom.support_ker, C.range_ι, w646953.closure_eq]
    exact w512847.symm
  have w344470 : (Scheme.Hom.ker C.ι).support = Z := TopologicalSpace.Closeds.ext w890093
  have w307406 : Scheme.IdealSheafData.vanishingIdeal Z = (Scheme.Hom.ker C.ι).radical := by
    rw [← w344470]
    exact Scheme.IdealSheafData.vanishingIdeal_support
  have hsupp : (Scheme.IdealSheafData.vanishingIdeal Z).support = Z := by
    rw [w307406, Scheme.IdealSheafData.support_radical]
    exact w344470
  have hrange :
      Set.range ⇑(Scheme.IdealSheafData.vanishingIdeal Z).subschemeι = (C : Set X) := by
    rw [Scheme.IdealSheafData.range_subschemeι, hsupp]
    exact w512847
  have hle : Scheme.Hom.ker C.ι ≤
      Scheme.Hom.ker (Scheme.IdealSheafData.vanishingIdeal Z).subschemeι := by
    rw [Scheme.IdealSheafData.ker_subschemeι, w307406]
    exact Scheme.IdealSheafData.le_radical _
  let φ : (Scheme.IdealSheafData.vanishingIdeal Z).subscheme ⟶ C.toScheme :=
    IsClosedImmersion.lift C.ι (Scheme.IdealSheafData.vanishingIdeal Z).subschemeι hle
  have hφ : φ ≫ C.ι = (Scheme.IdealSheafData.vanishingIdeal Z).subschemeι :=
    IsClosedImmersion.lift_fac _ _ hle
  have w359008 : ∀ x, ⇑C.ι (⇑φ x) =
      ⇑(Scheme.IdealSheafData.vanishingIdeal Z).subschemeι x := by
    intro x
    rw [← hφ]
    simp
  have hinj : Function.Injective ⇑C.ι := C.ι.isOpenEmbedding.injective
  have hsurj : Function.Surjective ⇑φ := by
    intro y
    have hy : ⇑C.ι y ∈ Set.range ⇑(Scheme.IdealSheafData.vanishingIdeal Z).subschemeι := by
      rw [hrange, ← C.range_ι]
      exact Set.mem_range_self y
    obtain ⟨x, hx⟩ := hy
    refine ⟨x, hinj ?_⟩
    rw [w359008 x]
    exact hx
  have : IsPreimmersion (φ ≫ C.ι) := by rw [hφ]; infer_instance
  have : IsPreimmersion φ := IsPreimmersion.of_comp φ C.ι
  have : IsClosedImmersion φ :=
    IsClosedImmersion.of_isPreimmersion φ (by rw [hsurj.range_eq]; exact isClosed_univ)
  have w441061 : Scheme.Hom.ker φ = ⊥ := by
    rw [← Scheme.IdealSheafData.support_eq_top_iff]
    refine TopologicalSpace.Closeds.ext ?_
    rw [Scheme.Hom.support_ker, hsurj.range_eq, closure_univ]
    simp
  have : IsIso φ := IsClosedImmersion.isIso_iff_ker_eq_bot.mpr w441061
  exact ⟨asIso φ, hφ⟩

theorem w145512
    {X : Scheme} [IsReduced X] (C : X.Opens) (hC : IsClosed (C : Set X)) :
    ∃ e : (Scheme.IdealSheafData.vanishingIdeal
        (⟨(C : Set X), hC⟩ : TopologicalSpace.Closeds X)).subscheme ≅ C.toScheme,
      e.hom ≫ C.ι =
        (Scheme.IdealSheafData.vanishingIdeal
          (⟨(C : Set X), hC⟩ : TopologicalSpace.Closeds X)).subschemeι :=
  w927411 C _ rfl

def w512400 {X : Scheme} (C : X.Opens) (hC : IsClosed (C : Set X)) : X.Opens :=
  ⟨(C : Set X)ᶜ, hC.isOpen_compl⟩

@[simp]
theorem w963603 {X : Scheme} (C : X.Opens) (hC : IsClosed (C : Set X)) :
    ((w512400 C hC : X.Opens) : Set X) = (C : Set X)ᶜ := rfl

theorem w392902 {X : Scheme} (C : X.Opens) (hC : IsClosed (C : Set X)) :
    C ⊔ w512400 C hC = ⊤ := by
  apply TopologicalSpace.Opens.ext
  rw [TopologicalSpace.Opens.coe_sup, w963603, TopologicalSpace.Opens.coe_top]
  exact Set.union_compl_self _

theorem w428200 {X : Scheme} (C : X.Opens) (hC : IsClosed (C : Set X)) :
    C ⊓ w512400 C hC = ⊥ := by
  apply TopologicalSpace.Opens.ext
  rw [TopologicalSpace.Opens.coe_inf, w963603, TopologicalSpace.Opens.coe_bot]
  exact Set.inter_compl_self _

private theorem w503584 {W Y : Scheme} (hW : IsEmpty ↥W) (f g : W ⟶ Y) : f = g := by
  have := hW
  exact Limits.IsInitial.hom_ext isInitialOfIsEmpty f g

private theorem w107700 {X : Scheme} (C U : X.Opens)
    (h : Disjoint (C : Set X) (U : Set X)) :
    IsEmpty ↥(Limits.pullback C.ι U.ι) := by
  refine ⟨fun w => ?_⟩
  have w500537 : ⇑(Limits.pullback.fst C.ι U.ι ≫ C.ι) w
      = ⇑(Limits.pullback.snd C.ι U.ι ≫ U.ι) w :=
    congrArg (fun m : (Limits.pullback C.ι U.ι ⟶ X) => ⇑m w) Limits.pullback.condition
  rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply] at w500537
  have h1 : ⇑C.ι (⇑(Limits.pullback.fst C.ι U.ι) w) ∈ (C : Set X) := by
    rw [← C.range_ι]
    exact Set.mem_range_self _
  have h2 : ⇑U.ι (⇑(Limits.pullback.snd C.ι U.ι) w) ∈ (U : Set X) := by
    rw [← U.range_ι]
    exact Set.mem_range_self _
  rw [← w500537] at h2
  exact Set.disjoint_left.mp h h1 h2

private def w647267 {X : Scheme} (C U : X.Opens) : Bool → X.Opens
  | true => C
  | false => U

private theorem w858478 {X : Scheme} (C U : X.Opens) (hsup : C ⊔ U = ⊤) :
    ∀ x : ↥X, ∃ (b : Bool) (y : ↥(w647267 C U b).toScheme), ⇑(w647267 C U b).ι y = x := by
  intro x
  have h : ((C : Set X) ∪ (U : Set X)) = (Set.univ : Set X) := by
    have h0 : ((C ⊔ U : X.Opens) : Set X) = ((⊤ : X.Opens) : Set X) := by rw [hsup]
    rw [TopologicalSpace.Opens.coe_sup, TopologicalSpace.Opens.coe_top] at h0
    exact h0
  have hx : x ∈ (C : Set X) ∪ (U : Set X) := by rw [h]; trivial
  rcases hx with hx | hx
  · have hx' : x ∈ Set.range ⇑C.ι := by rw [C.range_ι]; exact hx
    obtain ⟨y, hy⟩ := hx'
    exact ⟨true, y, hy⟩
  · have hx' : x ∈ Set.range ⇑U.ι := by rw [U.range_ι]; exact hx
    obtain ⟨y, hy⟩ := hx'
    exact ⟨false, y, hy⟩

private noncomputable def w015652 {X : Scheme} (C U : X.Opens) (hsup : C ⊔ U = ⊤) :
    X.OpenCover :=
  Scheme.Cover.mkOfCovers Bool (fun b => (w647267 C U b).toScheme)
    (fun b => (w647267 C U b).ι) (w858478 C U hsup)

private noncomputable def w733589 {X : Scheme} (C U : X.Opens) :
    ∀ b : Bool, (w647267 C U b).toScheme ⟶ (C.toScheme ⨿ U.toScheme)
  | true => Limits.coprod.inl
  | false => Limits.coprod.inr

private theorem w233583 {X : Scheme} (C U : X.Opens) (hinf : C ⊓ U = ⊥) :
    ∀ b b' : Bool,
      Limits.pullback.fst (w647267 C U b).ι (w647267 C U b').ι ≫ w733589 C U b
        = Limits.pullback.snd (w647267 C U b).ι (w647267 C U b').ι ≫ w733589 C U b' := by
  have h0 : ((C ⊓ U : X.Opens) : Set X) = ((⊥ : X.Opens) : Set X) := by rw [hinf]
  rw [TopologicalSpace.Opens.coe_inf, TopologicalSpace.Opens.coe_bot] at h0
  have hdisj : Disjoint (C : Set X) (U : Set X) := Set.disjoint_iff_inter_eq_empty.mpr h0
  intro b b'
  cases b <;> cases b'
  · show Limits.pullback.fst U.ι U.ι ≫ (Limits.coprod.inr : U.toScheme ⟶ _)
      = Limits.pullback.snd U.ι U.ι ≫ (Limits.coprod.inr : U.toScheme ⟶ _)
    have h : Limits.pullback.fst U.ι U.ι = Limits.pullback.snd U.ι U.ι :=
      (cancel_mono U.ι).mp Limits.pullback.condition
    rw [h]
  · show Limits.pullback.fst U.ι C.ι ≫ (Limits.coprod.inr : U.toScheme ⟶ _)
      = Limits.pullback.snd U.ι C.ι ≫ (Limits.coprod.inl : C.toScheme ⟶ _)
    exact w503584 (w107700 U C hdisj.symm) _ _
  · show Limits.pullback.fst C.ι U.ι ≫ (Limits.coprod.inl : C.toScheme ⟶ _)
      = Limits.pullback.snd C.ι U.ι ≫ (Limits.coprod.inr : U.toScheme ⟶ _)
    exact w503584 (w107700 C U hdisj) _ _
  · show Limits.pullback.fst C.ι C.ι ≫ (Limits.coprod.inl : C.toScheme ⟶ _)
      = Limits.pullback.snd C.ι C.ι ≫ (Limits.coprod.inl : C.toScheme ⟶ _)
    have h : Limits.pullback.fst C.ι C.ι = Limits.pullback.snd C.ι C.ι :=
      (cancel_mono C.ι).mp Limits.pullback.condition
    rw [h]

private noncomputable def w230235 {X : Scheme} (C U : X.Opens) (hsup : C ⊔ U = ⊤)
    (hinf : C ⊓ U = ⊥) : X ⟶ (C.toScheme ⨿ U.toScheme) :=
  (w015652 C U hsup).glueMorphisms (w733589 C U) (w233583 C U hinf)

theorem w094554 {X : Scheme} (C U : X.Opens)
    (hsup : C ⊔ U = ⊤) (hinf : C ⊓ U = ⊥) :
    IsIso (Limits.coprod.desc C.ι U.ι) := by
  have hC : C.ι ≫ w230235 C U hsup hinf = Limits.coprod.inl :=
    (w015652 C U hsup).ι_glueMorphisms (w733589 C U) (w233583 C U hinf) true
  have hU : U.ι ≫ w230235 C U hsup hinf = Limits.coprod.inr :=
    (w015652 C U hsup).ι_glueMorphisms (w733589 C U) (w233583 C U hinf) false
  refine ⟨⟨w230235 C U hsup hinf, ?_, ?_⟩⟩
  · apply Limits.coprod.hom_ext
    · rw [← Category.assoc, Limits.coprod.inl_desc, hC, Category.comp_id]
    · rw [← Category.assoc, Limits.coprod.inr_desc, hU, Category.comp_id]
  · apply (w015652 C U hsup).hom_ext
    have w036682 : ∀ b : Bool,
        (w647267 C U b).ι ≫ (w230235 C U hsup hinf ≫ Limits.coprod.desc C.ι U.ι)
          = (w647267 C U b).ι ≫ 𝟙 X := by
      intro b
      cases b
      · show U.ι ≫ (w230235 C U hsup hinf ≫ Limits.coprod.desc C.ι U.ι) = U.ι ≫ 𝟙 X
        rw [← Category.assoc, hU, Limits.coprod.inr_desc, Category.comp_id]
      · show C.ι ≫ (w230235 C U hsup hinf ≫ Limits.coprod.desc C.ι U.ι) = C.ι ≫ 𝟙 X
        rw [← Category.assoc, hC, Limits.coprod.inl_desc, Category.comp_id]
    exact w036682

theorem w386819 {X : Scheme} (C : X.Opens) (hC : IsClosed (C : Set X)) :
    IsIso (Limits.coprod.desc C.ι (w512400 C hC).ι) :=
  w094554 C (w512400 C hC) (w392902 C hC) (w428200 C hC)

theorem w090469 {X : Scheme} (C U : X.Opens)
    (hsup : C ⊔ U = ⊤) (hinf : C ⊓ U = ⊥) :
    ∃ e : (C.toScheme ⨿ U.toScheme) ≅ X, e.hom = Limits.coprod.desc C.ι U.ι :=
  ⟨@asIso _ _ _ _ _ (w094554 C U hsup hinf), rfl⟩

theorem w404120 {X : Scheme} (U V : X.Opens) (h : IsCompl U V) :
    IsIso (Limits.coprod.desc U.ι V.ι) :=
  w094554 U V h.sup_eq_top h.inf_eq_bot

theorem w776157 {X : Scheme} (U V : X.Opens) (h : IsCompl U V) :
    ∃ e : (U.toScheme ⨿ V.toScheme) ≅ X, e.hom = Limits.coprod.desc U.ι V.ι :=
  w090469 U V h.sup_eq_top h.inf_eq_bot

theorem w375545 {X : Scheme} (U V : X.Opens) (h : IsCompl U V) :
    ∃ e : X ≅ (U.toScheme ⨿ V.toScheme),
      e.inv = Limits.coprod.desc U.ι V.ι ∧ U.ι ≫ e.hom = Limits.coprod.inl ∧
        V.ι ≫ e.hom = Limits.coprod.inr := by
  obtain ⟨e, he⟩ := w776157 U V h
  refine ⟨e.symm, he, ?_, ?_⟩
  · rw [Iso.symm_hom, Iso.comp_inv_eq, he, Limits.coprod.inl_desc]
  · rw [Iso.symm_hom, Iso.comp_inv_eq, he, Limits.coprod.inr_desc]

end w947660
