import P.M05289

noncomputable section

open CategoryTheory AlgebraicGeometry

namespace w439130.w772194.v795747.w403019

theorem w671043 {X : Scheme.{0}} (x : X) : ∃ U : X.affineOpens, x ∈ U.1 := by
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  exact ⟨⟨U, hU⟩, hxU⟩

theorem w609516 {X : Scheme.{0}} (I : X.IdealSheafData) {x : X}
    {U V : X.affineOpens} (hUV : U ≤ V) (hx : x ∈ U.1) (hxV : x ∈ V.1) :
    (I.ideal V).map (X.presheaf.germ V.1 x hxV).hom =
      (I.ideal U).map (X.presheaf.germ U.1 x hx).hom := by
  rw [← I.map_ideal' (homOfLE (show U.1 ≤ V.1 from hUV)).op, Ideal.map_map,
    ← CommRingCat.hom_comp, X.presheaf.germ_res]

theorem w762146 {X : Scheme.{0}} (I : X.IdealSheafData) {x : X} (U : X.affineOpens)
    (hx : x ∈ U.1) : w787969 I x = (I.ideal U).map (X.presheaf.germ U.1 x hx).hom := by
  apply le_antisymm
  · rw [w787969, Ideal.span_le]
    rintro _ ⟨V, hxV, a, ha, rfl⟩
    obtain ⟨f, g, hfg, hxf⟩ := exists_basicOpen_le_affine_inter U.2 V.2 x ⟨hx, hxV⟩
    have hWV : X.affineBasicOpen g ≤ V := X.affineBasicOpen_le g
    have hWU : X.affineBasicOpen g ≤ U := by
      change X.basicOpen g ≤ U.1
      rw [← hfg]
      exact X.basicOpen_le f
    have hxW : x ∈ (X.affineBasicOpen g).1 := by
      change x ∈ X.basicOpen g
      rw [← hfg]
      exact hxf
    rw [w609516 I hWU hxW hx, ← w609516 I hWV hxW hxV]
    exact Ideal.mem_map_of_mem _ ha
  · rw [Ideal.map_le_iff_le_comap]
    intro a ha
    exact Ideal.subset_span ⟨U, hx, a, ha, rfl⟩

theorem w239401 {X Y : Scheme.{0}} (f : X ⟶ Y) :
    X.presheaf.map (homOfLE (le_top : f ⁻¹ᵁ (⊤ : Y.Opens) ≤ ⊤)).op = 𝟙 _ :=
  X.presheaf.map_id _

theorem w731113 {X : Scheme.{0}} :
    X.presheaf.map (homOfLE (le_top : (⊤ : X.Opens) ≤ ⊤)).op = 𝟙 _ :=
  X.presheaf.map_id _

theorem w046575 {X Y : Scheme.{0}} [IsAffine X] [IsAffine Y] (f : X ⟶ Y)
    (I : Y.IdealSheafData) :
    (I.comap f).ideal ⟨⊤, isAffineOpen_top X⟩ =
      (I.ideal ⟨⊤, isAffineOpen_top Y⟩).map f.appTop.hom := by
  apply le_antisymm
  · have hle : I.comap f ≤ Scheme.IdealSheafData.ofIdealTop
        ((I.ideal ⟨⊤, isAffineOpen_top Y⟩).map f.appTop.hom) := by
      rw [← Scheme.IdealSheafData.le_map_iff_comap_le]
      apply Scheme.IdealSheafData.le_of_isAffine
      rw [Scheme.IdealSheafData.ideal_map_of_isAffineHom,
        Scheme.IdealSheafData.ofIdealTop_ideal, w239401]
      intro a ha
      exact Ideal.mem_map_of_mem _ (Ideal.mem_map_of_mem f.appTop.hom ha)
    refine (hle ⟨⊤, isAffineOpen_top X⟩).trans ?_
    rw [Scheme.IdealSheafData.ofIdealTop_ideal, w731113]
    exact Ideal.map_le_iff_le_comap.mpr fun a ha ↦ ha
  · have hle := Scheme.IdealSheafData.le_map_comap I f ⟨⊤, isAffineOpen_top Y⟩
    rw [Scheme.IdealSheafData.ideal_map_of_isAffineHom] at hle
    exact Ideal.map_le_of_le_comap hle

theorem w224150 {X Y : Scheme.{0}} [IsAffine X] [IsAffine Y] (f : X ⟶ Y)
    (I : Y.IdealSheafData) (x : X) :
    w787969 (I.comap f) x = (w787969 I (f x)).map (f.stalkMap x).hom := by
  rw [w762146 _ ⟨⊤, isAffineOpen_top X⟩ (show x ∈ (⊤ : X.Opens) from trivial),
    w762146 _ ⟨⊤, isAffineOpen_top Y⟩ (show f x ∈ (⊤ : Y.Opens) from trivial),
    w046575, Ideal.map_map, Ideal.map_map, ← CommRingCat.hom_comp,
    ← CommRingCat.hom_comp, Scheme.Hom.germ_stalkMap]
  rfl

theorem w163552 {R S : CommRingCat.{0}} (e : R ≅ S) (J : Ideal R) :
    J.comap e.inv.hom = J.map e.hom.hom :=
  Ideal.comap_symm e.commRingCatIsoToRingEquiv

theorem w003003 {X Y : Scheme.{0}} (f : X ⟶ Y) [IsOpenImmersion f]
    (I : Y.IdealSheafData) (x : X) :
    w787969 (I.comap f) x = (w787969 I (f x)).map (f.stalkMap x).hom := by
  obtain ⟨U, hx⟩ := w671043 x
  have hU : IsAffineOpen U.1 := U.2
  have hfx : f x ∈ f ''ᵁ U.1 := (Scheme.Hom.apply_mem_image_iff f).mpr hx
  rw [w762146 _ U hx, w762146 _ ⟨f ''ᵁ U.1, hU.image_of_isOpenImmersion f⟩ hfx,
    Scheme.IdealSheafData.ideal_comap_of_isOpenImmersion, w163552, Ideal.map_map,
    Ideal.map_map, ← CommRingCat.hom_comp, ← CommRingCat.hom_comp, Scheme.Hom.germ_stalkMap,
    Scheme.Hom.appIso_hom, Category.assoc, X.presheaf.germ_res]

theorem w874993 {R S : CommRingCat.{0}} (φ : R ⟶ S) [IsIso φ] {J K : Ideal R}
    (h : J.map φ.hom = K.map φ.hom) : J = K := by
  have := congrArg (Ideal.map (inv φ).hom) h
  simpa [Ideal.map_map, ← CommRingCat.hom_comp] using this

theorem w905850 {X Y : Scheme.{0}} (I : Y.IdealSheafData) (x : X) (g h : X ⟶ Y)
    (hgh : g = h) :
    (w787969 I (g x)).map (g.stalkMap x).hom = (w787969 I (h x)).map (h.stalkMap x).hom := by
  subst hgh
  rfl

theorem w653483 {X Y : Scheme.{0}} (f : X ⟶ Y) (I : Y.IdealSheafData) (x : X) :
    w787969 (I.comap f) x = (w787969 I (f.base x)).map (f.stalkMap x).hom := by
  obtain ⟨V, hfx⟩ := w671043 (f.base x)
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, hUV⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open
    (show x ∈ ((f ⁻¹ᵁ V.1 : X.Opens) : Set X) from hfx) (f ⁻¹ᵁ V.1).2
  have e : U ≤ f ⁻¹ᵁ V.1 := hUV
  have : IsAffine U := hU
  have : IsAffine V.1 := V.2
  obtain ⟨x', rfl⟩ : ∃ x' : ((U : X.Opens) : Scheme.{0}), Scheme.Opens.ι U x' = x :=
    ⟨⟨x, hxU⟩, rfl⟩
  have h1 := w003003 (Scheme.Opens.ι U) (I.comap f) x'
  have h3 := w224150 (f.resLE V.1 U e) (I.comap (Scheme.Opens.ι V.1)) x'
  have h4 := w003003 (Scheme.Opens.ι V.1) I
    (f.resLE V.1 U e x')
  have e2 : (I.comap (Scheme.Opens.ι V.1)).comap (f.resLE V.1 U e) =
      (I.comap f).comap (Scheme.Opens.ι U) := by
    rw [← Scheme.IdealSheafData.comap_comp, ← Scheme.IdealSheafData.comap_comp,
      Scheme.Hom.resLE_comp_ι]
  rw [h4, Ideal.map_map, ← CommRingCat.hom_comp, ← Scheme.Hom.stalkMap_comp, e2] at h3
  have h5 := h1.symm.trans (h3.trans (w905850 I x' _ _
    (Scheme.Hom.resLE_comp_ι f e)))
  rw [Scheme.Hom.stalkMap_comp] at h5
  exact w874993 _ (h5.trans (Ideal.map_map
    (Scheme.Hom.stalkMap f (Scheme.Opens.ι U x')).hom
    (Scheme.Hom.stalkMap (Scheme.Opens.ι U) x').hom).symm)

theorem w700884 {X : Scheme.{0}} (I : X.IdealSheafData) (x : X) :
    w787969 I.radical x = (w787969 I x).radical := by
  obtain ⟨U, hx⟩ := w671043 x
  have hU : IsAffineOpen U.1 := U.2
  rw [w762146 _ U hx, w762146 _ U hx, Scheme.IdealSheafData.radical_ideal]
  let := X.presheaf.algebra_section_stalk (U := U.1) ⟨x, hx⟩
  have := hU.isLocalization_stalk ⟨x, hx⟩
  exact IsLocalization.map_radical (hU.primeIdealOf ⟨x, hx⟩).asIdeal.primeCompl
    (X.presheaf.stalk x) (I.ideal U)

theorem w785511 {X : Scheme.{0}} (x : X) : w787969 (⊥ : X.IdealSheafData) x = ⊥ := by
  obtain ⟨U, hx⟩ := w671043 x
  rw [w762146 _ U hx]
  exact Ideal.map_bot

theorem w856242 {X X' : Scheme.{0}} (f : X' ⟶ X) (J : X.IdealSheafData) :
    w947660.w186931 f J.support = (J.comap f).radical := by
  rw [← Scheme.IdealSheafData.vanishingIdeal_support, Scheme.IdealSheafData.support_comap]
  rfl

end w439130.w772194.v795747.w403019
