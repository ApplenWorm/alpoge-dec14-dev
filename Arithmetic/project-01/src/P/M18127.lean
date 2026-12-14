import P.M40030
import P.M54959

noncomputable section

open CategoryTheory AlgebraicGeometry

namespace w439130.w772194.w631018

variable {X X' : Scheme.{0}}

def w140899 (J : X.IdealSheafData) {A : Type} [CommRing A]
    (ι : Spec (CommRingCat.of A) ⟶ X) : Ideal A :=
  ((J.comap ι).ideal ⟨⊤, isAffineOpen_top _⟩).comap (Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom

theorem w974843 {R S : CommRingCat.{0}} (e : R ≅ S) (I : Ideal R) :
    I.comap e.inv.hom = I.map e.hom.hom :=
  Ideal.comap_symm (I := I) e.commRingCatIsoToRingEquiv

theorem w520369 {R S : CommRingCat.{0}} (e : R ≅ S) (I : Ideal R) :
    (I.map e.hom.hom).map e.inv.hom = I := by
  rw [Ideal.map_map, ← CommRingCat.hom_comp, e.hom_inv_id, CommRingCat.hom_id, Ideal.map_id]

theorem w213047 {R S : CommRingCat.{0}} (e : R ≅ S) {f : S}
    (hf : f ∈ nonZeroDivisors S) : e.inv.hom f ∈ nonZeroDivisors R := by
  rw [mem_nonZeroDivisors_iff_right] at hf ⊢
  intro x hx
  have h1 : e.hom.hom x * f = 0 := by
    have := congrArg e.hom.hom hx
    rwa [map_mul, map_zero, ← CommRingCat.comp_apply, e.inv_hom_id, CommRingCat.id_apply]
      at this
  have h2 := congrArg e.inv.hom (hf _ h1)
  rwa [← CommRingCat.comp_apply, e.hom_inv_id, CommRingCat.id_apply, map_zero] at h2

theorem w344303 {Y Z : Scheme.{0}} {f g : Y ⟶ Z} (h : f = g) (U : Z.Opens)
    (V : Y.Opens) (e : V ≤ f ⁻¹ᵁ U) : f.appLE U V e = g.appLE U V (h ▸ e) := by
  subst h
  rfl

theorem w977272 (J : X.IdealSheafData) {A B : Type} [CommRing A] [CommRing B]
    (ι : Spec (CommRingCat.of A) ⟶ X) (φ : A →+* B) :
    w140899 J (Spec.map (CommRingCat.ofHom φ) ≫ ι) = (w140899 J ι).map φ := by
  unfold w140899
  rw [Scheme.IdealSheafData.comap_comp,
    w007865 (J.comap ι) (Spec.map (CommRingCat.ofHom φ)) ⟨⊤, isAffineOpen_top _⟩
      ⟨⊤, isAffineOpen_top _⟩ le_top,
    w974843, w974843, Ideal.map_map, Ideal.map_map]
  congr 1
  have h := Scheme.ΓSpecIso_naturality (CommRingCat.ofHom φ)
  rw [← CommRingCat.hom_comp]
  change _ = ((Scheme.ΓSpecIso _).hom ≫ CommRingCat.ofHom φ).hom
  rw [← h]
  congr 2

theorem w592424 (J : X.IdealSheafData) {B : Type} [CommRing B]
    (ι : Spec (CommRingCat.of B) ⟶ X) (f : B) (hf : f ∈ nonZeroDivisors B)
    (h : w140899 J ι = Ideal.span {f}) : w947660.w700544 (J.comap ι) := by
  refine w165842 (J.comap ι) ((Scheme.ΓSpecIso _).inv.hom f)
    (w213047 _ hf) ?_
  unfold w140899 at h
  rw [w974843] at h
  rw [← w520369 (Scheme.ΓSpecIso (CommRingCat.of B))
    ((J.comap ι).ideal ⟨⊤, isAffineOpen_top _⟩), h, Ideal.map_span, Set.image_singleton]

theorem w483271 (J : X.IdealSheafData) {A B : Type} [CommRing A] [CommRing B]
    [IsDomain B] (ι : Spec (CommRingCat.of A) ⟶ X) {n : ℕ} (am : Fin n → A)
    (w513829 : w140899 J ι = Ideal.span (Set.range am)) (φ : A →+* B) (l : Fin n)
    (hl : φ (am l) ≠ 0) (w157548 : ∀ m, φ (am l) ∣ φ (am m)) :
    w947660.w700544 (J.comap (Spec.map (CommRingCat.ofHom φ) ≫ ι)) := by
  refine w592424 J _ (φ (am l)) (mem_nonZeroDivisors_of_ne_zero hl) ?_
  rw [w977272, w513829, Ideal.map_span, ← Set.range_comp]
  apply le_antisymm
  · rw [Ideal.span_le]
    rintro _ ⟨m, rfl⟩
    exact Ideal.mem_span_singleton.mpr (w157548 m)
  · rw [Ideal.span_singleton_le_iff_mem]
    exact Ideal.subset_span ⟨l, rfl⟩

def w837537 (π : X' ⟶ X) {A : Type} [CommRing A] (ι : Spec (CommRingCat.of A) ⟶ X)
    [IsOpenImmersion ι] (W : X'.Opens) (hW : W ≤ π ⁻¹ᵁ (ι ''ᵁ ⊤)) :
    CommRingCat.of A ⟶ Γ(X', W) :=
  (Scheme.ΓSpecIso _).inv ≫ (ι.appIso ⊤).inv ≫ π.appLE (ι ''ᵁ ⊤) W hW

theorem w005384 (J : X.IdealSheafData) (π : X' ⟶ X) {A : Type} [CommRing A]
    (ι : Spec (CommRingCat.of A) ⟶ X) [IsOpenImmersion ι] (W : X'.affineOpens)
    (hW : W.1 ≤ π ⁻¹ᵁ (ι ''ᵁ ⊤)) :
    (J.comap π).ideal W = (w140899 J ι).map (w837537 π ι W.1 hW).hom := by
  have hV : IsAffineOpen (ι ''ᵁ ⊤) := (isAffineOpen_top _).image_of_isOpenImmersion ι
  rw [w007865 J π W ⟨ι ''ᵁ ⊤, hV⟩ hW]
  have h1 := J.ideal_comap_of_isOpenImmersion ι ⟨⊤, isAffineOpen_top _⟩
  rw [w974843] at h1
  have h2 : J.ideal ⟨ι ''ᵁ ⊤, hV⟩ = (w140899 J ι).map
      ((Scheme.ΓSpecIso _).inv ≫ (ι.appIso ⊤).inv).hom := by
    rw [w140899, w974843, CommRingCat.hom_comp, ← Ideal.map_map,
      w520369, h1]
    exact (w520369 _ _).symm
  rw [h2, Ideal.map_map, ← CommRingCat.hom_comp]
  rfl

theorem w689319 (π : X' ⟶ X) {A : Type} [CommRing A] (ι : Spec (CommRingCat.of A) ⟶ X)
    [IsOpenImmersion ι] (W : X'.Opens) (w752705 : IsAffineOpen W) (hW : W ≤ π ⁻¹ᵁ (ι ''ᵁ ⊤)) :
    Spec.map (w837537 π ι W hW) ≫ ι = w752705.fromSpec ≫ π := by
  have hV : IsAffineOpen (ι ''ᵁ ⊤) := (isAffineOpen_top _).image_of_isOpenImmersion ι
  have e1 := IsAffineOpen.SpecMap_appLE_fromSpec π hV w752705 hW
  have e2 := IsAffineOpen.SpecMap_appLE_fromSpec ι hV (isAffineOpen_top _)
    (ι.preimage_image_eq ⊤).ge
  rw [← Scheme.Hom.appIso_hom', IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv] at e2
  rw [w837537, Spec.map_comp, Category.assoc, ← e2, Spec.map_comp, Category.assoc,
    ← Spec.map_comp_assoc (Scheme.Hom.appIso ι ⊤).hom, Iso.hom_inv_id, Spec.map_id,
    Category.id_comp]
  exact e1

theorem w742924 (π : X' ⟶ X) {A : Type} [CommRing A]
    (ι : Spec (CommRingCat.of A) ⟶ X) [IsOpenImmersion ι] {W₁ W₂ : X'.Opens} (h : W₁ ≤ W₂)
    (hW₂ : W₂ ≤ π ⁻¹ᵁ (ι ''ᵁ ⊤)) :
    w837537 π ι W₁ (h.trans hW₂) = w837537 π ι W₂ hW₂ ≫ X'.presheaf.map (homOfLE h).op := by
  simp [w837537]

theorem w267372 (π : X' ⟶ X) {A A' : Type} [CommRing A] [CommRing A']
    (ι : Spec (CommRingCat.of A) ⟶ X) [IsOpenImmersion ι] (φ : A →+* A')
    (ι' : Spec (CommRingCat.of A') ⟶ X') (hι' : ι' ≫ π = Spec.map (CommRingCat.ofHom φ) ≫ ι)
    (W : X'.Opens) (hW : W ≤ π ⁻¹ᵁ (ι ''ᵁ ⊤)) :
    w837537 π ι W hW ≫ ι'.app W = CommRingCat.ofHom φ ≫ (Scheme.ΓSpecIso _).inv ≫
      (Spec (CommRingCat.of A')).presheaf.map (homOfLE (le_top : ι' ⁻¹ᵁ W ≤ ⊤)).op := by
  simp only [w837537, Category.assoc]
  rw [Scheme.Hom.app_eq_appLE ι', Scheme.Hom.appLE_comp_appLE, w344303 hι',
    Scheme.Hom.comp_appLE, Scheme.Hom.appIso_inv_app_assoc]
  erw [Scheme.Hom.map_appLE]
  rw [Scheme.Hom.appLE]
  erw [← Scheme.ΓSpecIso_inv_naturality_assoc]
  rfl

end w439130.w772194.w631018
