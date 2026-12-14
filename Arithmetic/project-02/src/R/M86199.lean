import Mathlib
import R.M94334
import R.M61719
import R.M66304
import R.M40120
import R.M09965
import R.M68617
import R.M97060
import R.M97966
import R.M29553
import R.M55916
import R.M49179
import R.M17658
import R.M91027
import R.M17238
import R.M29989
import R.M96559
import R.M00782
import R.M88987
import R.M04054
import R.M49967
import R.M19847
import R.M99152
import R.M27649

universe u v

open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace w947660

variable {A B C : Scheme.{u}}

def w045142 (γ : A ⟶ B) (W : A.Opens) (h : IsOpenImmersion (W.ι ≫ γ)) : B.Opens :=
  ⟨Set.range ⇑(W.ι ≫ γ).base, by
    have := h
    exact IsOpenImmersion.isOpen_range _⟩

theorem w908131 (γ : A ⟶ B) (W : A.Opens) (h : IsOpenImmersion (W.ι ≫ γ))
    (b : ↥B) : b ∈ w045142 γ W h ↔ ∃ w : W.toScheme, (W.ι ≫ γ).base w = b :=
  Iff.rfl

theorem w928197 (γ : A ⟶ B) (W : A.Opens) (h : IsOpenImmersion (W.ι ≫ γ)) :
    Set.range ⇑(W.ι ≫ γ).base = Set.range ⇑(w045142 γ W h).ι.base :=
  (Scheme.Opens.range_ι (w045142 γ W h)).symm

noncomputable def w935692 (γ : A ⟶ B) (W : A.Opens) (h : IsOpenImmersion (W.ι ≫ γ)) :
    W.toScheme ≅ (w045142 γ W h).toScheme :=
  letI : IsOpenImmersion (W.ι ≫ γ) := h
  IsOpenImmersion.isoOfRangeEq (W.ι ≫ γ) (w045142 γ W h).ι (w928197 γ W h)

theorem w019215 (γ : A ⟶ B) (W : A.Opens) (h : IsOpenImmersion (W.ι ≫ γ)) :
    (w935692 γ W h).hom ≫ (w045142 γ W h).ι = W.ι ≫ γ := by
  have : IsOpenImmersion (W.ι ≫ γ) := h
  have hsub : Set.range ⇑(W.ι ≫ γ).base ⊆ Set.range ⇑(w045142 γ W h).ι.base := by
    intro x hx
    rw [← w928197 γ W h]
    exact hx
  exact IsOpenImmersion.lift_fac (w045142 γ W h).ι (W.ι ≫ γ) hsub

theorem w974757 (γ : A ⟶ B) (W : A.Opens) (h : IsOpenImmersion (W.ι ≫ γ)) :
    (w935692 γ W h).inv ≫ W.ι ≫ γ = (w045142 γ W h).ι := by
  have : IsOpenImmersion (W.ι ≫ γ) := h
  show (IsOpenImmersion.isoOfRangeEq (W.ι ≫ γ) (w045142 γ W h).ι
      (w928197 γ W h)).inv ≫ W.ι ≫ γ = (w045142 γ W h).ι
  simp

theorem w229464 (γ : A ⟶ B) (W : A.Opens) (h : IsOpenImmersion (W.ι ≫ γ))
    (f : B ⟶ C) :
    (w935692 γ W h).hom ≫ (w045142 γ W h).ι ≫ f = W.ι ≫ γ ≫ f := by
  rw [← Category.assoc, w019215, Category.assoc]

theorem w295876 (γ : A ⟶ B) (W : A.Opens) (h : IsOpenImmersion (W.ι ≫ γ))
    (f : B ⟶ C) :
    (w935692 γ W h).inv ≫ W.ι ≫ γ ≫ f = (w045142 γ W h).ι ≫ f := by
  have key : (w935692 γ W h).inv ≫ W.ι ≫ γ = (w045142 γ W h).ι := by
    rw [← w019215 γ W h, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  have w812489 : (w935692 γ W h).inv ≫ W.ι ≫ γ ≫ f
      = ((w935692 γ W h).inv ≫ W.ι ≫ γ) ≫ f := by
    simp only [Category.assoc]
  rw [w812489, key]

theorem w437195 (γ : A ⟶ B) [IsOpenImmersion γ] :
    w266125.w976215 γ := by
  intro x
  refine ⟨⊤, ?_, ?_⟩
  · trivial
  · infer_instance

theorem w921998 {A' : Scheme.{u}} (e : A' ≅ A) (γ : A ⟶ B)
    (h : w266125.w976215 γ) :
    w266125.w976215 (e.hom ≫ γ) := by
  intro x
  obtain ⟨U, hxU, hU⟩ := h (e.hom.base x)
  have w378539 : IsOpenImmersion (U.ι ≫ γ) := hU
  have w642795 : IsOpenImmersion (U.ι ≫ e.inv) := inferInstance
  refine ⟨w045142 e.inv U w642795, ?_, ?_⟩
  · have hmem : e.hom.base x ∈ Set.range ⇑U.ι.base := by
      rw [Scheme.Opens.range_ι]
      exact hxU
    obtain ⟨u, hu⟩ := hmem
    refine (w908131 e.inv U w642795 x).mpr ⟨u, ?_⟩
    have hc : (U.ι ≫ e.inv).base u = e.inv.base (U.ι.base u) := by simp
    have h1 : (e.hom ≫ e.inv).base x = e.inv.base (e.hom.base x) := by simp
    have h2 : (𝟙 A' : A' ⟶ A').base x = x := by simp
    have h0 : (e.hom ≫ e.inv).base x = (𝟙 A' : A' ⟶ A').base x := by rw [e.hom_inv_id]
    rw [hc, hu, ← h1, h0, h2]
  · have w036682 : (w045142 e.inv U w642795).ι ≫ e.hom ≫ γ
        = (w935692 e.inv U w642795).inv ≫ U.ι ≫ γ := by
      rw [← w974757 e.inv U w642795]
      simp
    rw [w036682]
    have : IsOpenImmersion (w935692 e.inv U w642795).inv := inferInstance
    infer_instance

theorem w383965 (γ : A ⟶ B)
    (hγ : w266125.w976215 γ) [AlgebraicGeometry.Surjective γ]
    (b : ↥B) :
    ∃ (U : A.Opens) (hU : IsOpenImmersion (U.ι ≫ γ)), b ∈ w045142 γ U hU := by
  obtain ⟨a, ha⟩ := AlgebraicGeometry.Surjective.surj (f := γ) b
  obtain ⟨U, haU, hU⟩ := hγ a
  have hmem : a ∈ Set.range ⇑U.ι.base := by
    rw [Scheme.Opens.range_ι]
    exact haU
  obtain ⟨w, hw⟩ := hmem
  refine ⟨U, hU, (w908131 γ U hU b).mpr ⟨w, ?_⟩⟩
  have h1 : (U.ι ≫ γ).base w = γ.base (U.ι.base w) := by simp
  rw [h1, hw, ha]

private theorem w316690 {R S : Type u} [CommRing R] [CommRing S]
    (ψ : R →+* S) (ψ' : S →+* R) (hinv : ∀ x, ψ' (ψ x) = x) {A C : Ideal R}
    (hle : A.map ψ ≤ C.map ψ) : A ≤ C := by
  intro a ha
  have h1 : ψ a ∈ C.map ψ := hle (Ideal.mem_map_of_mem ψ ha)
  have h2 : ψ' (ψ a) ∈ (C.map ψ).map ψ' := Ideal.mem_map_of_mem ψ' h1
  rw [hinv a, Ideal.map_map] at h2
  have h3 : ψ'.comp ψ = RingHom.id R := RingHom.ext hinv
  rw [h3, Ideal.map_id] at h2
  exact h2

private theorem w883972 {X : Scheme.{u}} {V : X.Opens}
    (hV : IsAffineOpen V) (S : Set Γ(X, V))
    (hcov : ∀ x : ↥X, x ∈ V → ∃ f ∈ S, x ∈ X.basicOpen f) :
    Ideal.span S = ⊤ := by
  rw [← hV.iSup_basicOpen_eq_self_iff]
  refine le_antisymm (iSup_le fun f => X.basicOpen_le (f : Γ(X, V))) ?_
  intro x hx
  obtain ⟨f, w296595, hxf⟩ := hcov x hx
  exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨f, w296595⟩, hxf⟩

private theorem w175457 {X : Scheme.{u}} {I J : X.IdealSheafData}
    {V W : X.Opens} (hVW : V ≤ W) (hIJ : I.comap W.ι ≤ J.comap W.ι) :
    I.comap V.ι ≤ J.comap V.ι := by
  have hsub : Set.range ⇑V.ι.base ⊆ Set.range ⇑W.ι.base := by
    rw [Scheme.Opens.range_ι, Scheme.Opens.range_ι]
    exact hVW
  have hfac : IsOpenImmersion.lift W.ι V.ι hsub ≫ W.ι = V.ι :=
    IsOpenImmersion.lift_fac W.ι V.ι hsub
  have h1 : (I.comap W.ι).comap (IsOpenImmersion.lift W.ι V.ι hsub) = I.comap V.ι := by
    rw [← Scheme.IdealSheafData.comap_comp, hfac]
  have h2 : (J.comap W.ι).comap (IsOpenImmersion.lift W.ι V.ι hsub) = J.comap V.ι := by
    rw [← Scheme.IdealSheafData.comap_comp, hfac]
  rw [← h1, ← h2]
  exact Scheme.IdealSheafData.comap_mono _ hIJ

private theorem w433884 {X : Scheme.{u}} {I J : X.IdealSheafData}
    (V : X.affineOpens)
    (hc : I.comap (V : X.Opens).ι ≤ J.comap (V : X.Opens).ι) :
    I.ideal V ≤ J.ideal V := by
  have : IsAffine (V : X.Opens).toScheme := V.2
  have w776756 : IsAffineOpen ((V : X.Opens).ι ''ᵁ (⊤ : (V : X.Opens).toScheme.Opens)) := by
    rw [Scheme.Opens.ι_image_top]
    exact V.2
  have e : (⊤ : (V : X.Opens).toScheme.Opens)
      ≤ (V : X.Opens).ι ⁻¹ᵁ ((V : X.Opens).ι ''ᵁ (⊤ : (V : X.Opens).toScheme.Opens)) :=
    fun x hx => ⟨x, hx, rfl⟩
  have hV : V = (⟨(V : X.Opens).ι ''ᵁ (⊤ : (V : X.Opens).toScheme.Opens), w776756⟩ : X.affineOpens) :=
    Subtype.ext (Scheme.Opens.ι_image_top _).symm
  have hI := Scheme.IdealSheafData.w513275 I (V : X.Opens).ι
      ⟨(V : X.Opens).ι ''ᵁ (⊤ : (V : X.Opens).toScheme.Opens), w776756⟩
      ⟨⊤, isAffineOpen_top (V : X.Opens).toScheme⟩ e
  have w513829 := Scheme.IdealSheafData.w513275 J (V : X.Opens).ι
      ⟨(V : X.Opens).ι ''ᵁ (⊤ : (V : X.Opens).toScheme.Opens), w776756⟩
      ⟨⊤, isAffineOpen_top (V : X.Opens).toScheme⟩ e
  have hle : (I.comap (V : X.Opens).ι).ideal ⟨⊤, isAffineOpen_top (V : X.Opens).toScheme⟩
      ≤ (J.comap (V : X.Opens).ι).ideal ⟨⊤, isAffineOpen_top (V : X.Opens).toScheme⟩ :=
    hc ⟨⊤, isAffineOpen_top (V : X.Opens).toScheme⟩
  rw [hI, w513829] at hle
  have happ : ((V : X.Opens).ι).appLE
        ((V : X.Opens).ι ''ᵁ (⊤ : (V : X.Opens).toScheme.Opens))
        (⊤ : (V : X.Opens).toScheme.Opens) e
      = (((V : X.Opens).ι).appIso (⊤ : (V : X.Opens).toScheme.Opens)).hom :=
    (Scheme.Hom.appIso_hom' _ _).symm
  rw [happ] at hle
  rw [hV]
  refine w316690 _
    ((((V : X.Opens).ι).appIso (⊤ : (V : X.Opens).toScheme.Opens)).inv.hom) ?_ hle
  intro x
  have hxx : ((V : X.Opens).ι.appIso (⊤ : (V : X.Opens).toScheme.Opens)).hom ≫
      ((V : X.Opens).ι.appIso (⊤ : (V : X.Opens).toScheme.Opens)).inv = 𝟙 _ :=
    Iso.hom_inv_id _
  have h2 : (((V : X.Opens).ι.appIso (⊤ : (V : X.Opens).toScheme.Opens)).hom ≫
      ((V : X.Opens).ι.appIso (⊤ : (V : X.Opens).toScheme.Opens)).inv).hom x = x := by
    rw [hxx]; simp
  simp only [CommRingCat.hom_comp, RingHom.coe_comp, Function.comp_apply] at h2
  exact h2

private theorem w245450 {X : Scheme.{u}} (V : X.affineOpens)
    (C : Ideal Γ(X, (V : X.Opens))) (f a : Γ(X, (V : X.Opens)))
    (hmem : (X.presheaf.map (homOfLE (X.basicOpen_le f)).op).hom a ∈
      Ideal.map (X.presheaf.map (homOfLE (X.basicOpen_le f)).op).hom C) :
    ∃ n : ℕ, f ^ n • a ∈ C := by
  have : IsLocalization.Away f Γ(X, X.basicOpen f) := V.2.isLocalization_basicOpen f
  have halg : (algebraMap Γ(X, (V : X.Opens)) Γ(X, X.basicOpen f))
      = (X.presheaf.map (homOfLE (X.basicOpen_le f)).op).hom := rfl
  rw [← halg] at hmem
  rw [IsLocalization.mem_map_algebraMap_iff (Submonoid.powers f)] at hmem
  obtain ⟨⟨⟨c, hc⟩, ⟨m, hm⟩⟩, heq⟩ := hmem
  obtain ⟨k, hk⟩ := hm
  have hk' : f ^ k = m := hk
  have heq' : (algebraMap Γ(X, (V : X.Opens)) Γ(X, X.basicOpen f)) (a * m)
      = (algebraMap Γ(X, (V : X.Opens)) Γ(X, X.basicOpen f)) c := by
    simpa using heq
  obtain ⟨d, hd⟩ :=
    (IsLocalization.eq_iff_exists (Submonoid.powers f) Γ(X, X.basicOpen f)).mp heq'
  obtain ⟨j, hj⟩ := d.2
  have hj' : f ^ j = (d : Γ(X, (V : X.Opens))) := hj
  refine ⟨j + k, ?_⟩
  have hmul : f ^ (j + k) * a = (d : Γ(X, (V : X.Opens))) * c := by
    rw [pow_add, hj', hk', mul_assoc, mul_comm m a]
    exact hd
  rw [smul_eq_mul, hmul]
  exact Ideal.mul_mem_left _ _ hc

theorem w021867 {ι : Type v} (U : ι → B.Opens)
    (hU : ∀ b : ↥B, ∃ i, b ∈ U i) (J K : B.IdealSheafData)
    (h : ∀ i, J.comap (U i).ι ≤ K.comap (U i).ι) : J ≤ K := by
  show ∀ V : B.affineOpens, J.ideal V ≤ K.ideal V
  intro V a ha
  have w440107 : IsAffineOpen (V : B.Opens) := V.2
  have w477261 : Ideal.span {f : Γ(B, (V : B.Opens)) | ∃ i, B.basicOpen f ≤ U i} = ⊤ := by
    refine w883972 w440107 _ ?_
    intro x hx
    obtain ⟨i, hi⟩ := hU x
    obtain ⟨f, w858944, hxf⟩ :=
      AlgebraicGeometry.IsAffineOpen.exists_basicOpen_le w440107 (⟨x, hi⟩ : ↥(U i)) hx
    exact ⟨f, ⟨i, w858944⟩, hxf⟩
  refine Submodule.mem_of_span_eq_top_of_smul_pow_mem (K.ideal V) _ w477261 a ?_
  rintro ⟨f, i, w858944⟩
  have hcomap : J.comap (B.basicOpen f).ι ≤ K.comap (B.basicOpen f).ι :=
    w175457 w858944 (h i)
  have w547959 : J.ideal (B.affineBasicOpen f) ≤ K.ideal (B.affineBasicOpen f) :=
    w433884 (B.affineBasicOpen f) hcomap
  have ha' : (B.presheaf.map (homOfLE (B.basicOpen_le f)).op).hom a
      ∈ J.ideal (B.affineBasicOpen f) := by
    rw [← J.map_ideal_basicOpen V f]
    exact Ideal.mem_map_of_mem _ ha
  have ha'' := w547959 ha'
  rw [← K.map_ideal_basicOpen V f] at ha''
  exact w245450 V (K.ideal V) f a ha''

private theorem w604297 {X Y : Scheme.{u}} (e : X ≅ Y) (I : Y.IdealSheafData) :
    (I.comap e.hom).comap e.inv = I := by
  rw [← Scheme.IdealSheafData.comap_comp, Iso.inv_hom_id, Scheme.IdealSheafData.comap_id]

theorem w191857 (γ : A ⟶ B)
    (hγ : w266125.w976215 γ) [AlgebraicGeometry.Surjective γ]
    (J K : B.IdealSheafData) (h : J.comap γ ≤ K.comap γ) : J ≤ K := by
  refine w021867
    (fun p : { U : A.Opens // IsOpenImmersion (U.ι ≫ γ) } => w045142 γ p.1 p.2) ?_ J K ?_
  · intro b
    obtain ⟨U, hU, hb⟩ := w383965 γ hγ b
    exact ⟨⟨U, hU⟩, hb⟩
  · rintro ⟨W, hW⟩
    show J.comap (w045142 γ W hW).ι ≤ K.comap (w045142 γ W hW).ι
    have key : ∀ L : B.IdealSheafData,
        (L.comap (w045142 γ W hW).ι).comap (w935692 γ W hW).hom
          = (L.comap γ).comap W.ι := by
      intro L
      rw [← Scheme.IdealSheafData.comap_comp, w019215,
        ← Scheme.IdealSheafData.comap_comp]
    have h1 : (J.comap (w045142 γ W hW).ι).comap (w935692 γ W hW).hom
        ≤ (K.comap (w045142 γ W hW).ι).comap (w935692 γ W hW).hom := by
      rw [key J, key K]
      exact Scheme.IdealSheafData.comap_mono W.ι h
    have h2 : ((J.comap (w045142 γ W hW).ι).comap (w935692 γ W hW).hom).comap
          (w935692 γ W hW).inv
        ≤ ((K.comap (w045142 γ W hW).ι).comap (w935692 γ W hW).hom).comap
          (w935692 γ W hW).inv :=
      Scheme.IdealSheafData.comap_mono (w935692 γ W hW).inv h1
    rwa [w604297, w604297] at h2

private theorem w831928 {X Y : Scheme.{u}} (U : X.Opens) (g : X ⟶ Y)
    (hg : AlgebraicGeometry.Smooth g) : AlgebraicGeometry.Smooth (U.ι ≫ g) := by
  have : AlgebraicGeometry.Smooth g := hg
  infer_instance

private theorem w235569 {X Y Z : Scheme.{u}} (e : X ≅ Y) (k : Y ⟶ Z)
    (hk : AlgebraicGeometry.Smooth (e.hom ≫ k)) : AlgebraicGeometry.Smooth k := by
  have : AlgebraicGeometry.Smooth (e.hom ≫ k) := hk
  have h2 : AlgebraicGeometry.Smooth (e.inv ≫ e.hom ≫ k) := inferInstance
  rwa [← Category.assoc, e.inv_hom_id, Category.id_comp] at h2

theorem w851638 {S : Scheme.{u}} (γ : A ⟶ B) (f : B ⟶ S)
    [IsZariskiLocalAtSource (@AlgebraicGeometry.Smooth.{u})]
    [AlgebraicGeometry.Surjective γ]
    (hγ : w266125.w976215 γ)
    (h : AlgebraicGeometry.Smooth (γ ≫ f)) : AlgebraicGeometry.Smooth f := by
  choose U hU hmem using fun b : ↥B => w383965 γ hγ b
  have htop : (⨆ b : ↥B, w045142 γ (U b) (hU b)) = ⊤ := by
    refine le_antisymm le_top ?_
    intro x _
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨x, hmem x⟩
  have w387345 : ∀ b : ↥B, AlgebraicGeometry.Smooth ((w045142 γ (U b) (hU b)).ι ≫ f) := by
    intro b
    refine w235569 (w935692 γ (U b) (hU b))
      ((w045142 γ (U b) (hU b)).ι ≫ f) ?_
    rw [w229464 γ (U b) (hU b) f]
    exact w831928 (U b) (γ ≫ f) h
  exact IsZariskiLocalAtSource.of_iSup_eq_top _ htop w387345

private theorem w134268 {X Y W : Scheme.{u}} (g : X ⟶ Y)
    (hg : w266125.w976215 g) (t : W ⟶ Y) :
    w266125.w976215 (Limits.pullback.snd g t) := by
  intro x
  obtain ⟨V, hxV, hV⟩ := hg ((Limits.pullback.fst g t).base x)
  have : IsOpenImmersion (V.ι ≫ g) := hV
  refine ⟨(Limits.pullback.fst g t) ⁻¹ᵁ V, hxV, ?_⟩
  have hsq : CategoryTheory.IsPullback
      (Limits.pullback.fst g t ∣_ V)
      (((Limits.pullback.fst g t) ⁻¹ᵁ V).ι ≫ Limits.pullback.snd g t)
      (V.ι ≫ g) t :=
    (AlgebraicGeometry.isPullback_morphismRestrict (Limits.pullback.fst g t) V).paste_vert
      (CategoryTheory.IsPullback.of_hasPullback g t)
  rw [← hsq.isoPullback_hom_snd]
  infer_instance

theorem w731611 {S : Scheme.{u}} (γ : A ⟶ B) (f : B ⟶ S)
    (Z : B.IdealSheafData)
    [IsZariskiLocalAtSource (@AlgebraicGeometry.Smooth.{u})]
    [AlgebraicGeometry.Surjective γ]
    (hγ : w266125.w976215 γ)
    (h : AlgebraicGeometry.Smooth ((Z.comap γ).subschemeι ≫ γ ≫ f)) :
    AlgebraicGeometry.Smooth (Z.subschemeι ≫ f) := by
  have h1 : AlgebraicGeometry.Smooth (Limits.pullback.fst γ Z.subschemeι ≫ γ ≫ f) := by
    refine w235569 (Z.comapIso γ)
      (Limits.pullback.fst γ Z.subschemeι ≫ γ ≫ f) ?_
    rw [← Category.assoc, Scheme.IdealSheafData.comapIso_hom_fst Z γ]
    exact h
  have h2 : AlgebraicGeometry.Smooth
      (Limits.pullback.snd γ Z.subschemeι ≫ Z.subschemeι ≫ f) := by
    rw [← Category.assoc, ← Limits.pullback.condition, Category.assoc]
    exact h1
  exact w851638 (Limits.pullback.snd γ Z.subschemeι) (Z.subschemeι ≫ f)
    (w134268 γ hγ Z.subschemeι) h2

private theorem w150064 {X Y : Scheme.{u}} {k : Type u} [Field k]
    (q : Y ⟶ Spec (CommRingCat.of k)) (γ : X ⟶ Y) {V W : X.Opens} (hWV : W ≤ V)
    (hW : IsOpenImmersion (W.ι ≫ γ)) {m : ℕ} (c : w624375 (γ ≫ q) V m) :
    ((w935692 γ W hW).inv ≫ X.homOfLE hWV ≫ c.map) ≫ w382548 k m
      = (w045142 γ W hW).ι ≫ q := by
  have h1 : (X.homOfLE hWV ≫ c.map) ≫ w382548 k m = W.ι ≫ γ ≫ q := by
    calc (X.homOfLE hWV ≫ c.map) ≫ w382548 k m
        = X.homOfLE hWV ≫ c.map ≫ w382548 k m := Category.assoc _ _ _
      _ = X.homOfLE hWV ≫ V.ι ≫ γ ≫ q := by rw [c.w876678]
      _ = (X.homOfLE hWV ≫ V.ι) ≫ γ ≫ q := (Category.assoc _ _ _).symm
      _ = W.ι ≫ γ ≫ q := by rw [Scheme.homOfLE_ι]
  calc ((w935692 γ W hW).inv ≫ X.homOfLE hWV ≫ c.map) ≫ w382548 k m
      = (w935692 γ W hW).inv ≫ (X.homOfLE hWV ≫ c.map) ≫ w382548 k m := by
        simp only [Category.assoc]
    _ = (w935692 γ W hW).inv ≫ W.ι ≫ γ ≫ q := by rw [h1]
    _ = (w045142 γ W hW).ι ≫ q := w295876 γ W hW q

private theorem w622344 {X Y : Scheme.{u}} {k : Type u} [Field k]
    (q : Y ⟶ Spec (CommRingCat.of k)) (γ : X ⟶ Y) {V W : X.Opens} (hWV : W ≤ V)
    (hW : IsOpenImmersion (W.ι ≫ γ)) {m : ℕ} (c : w624375 (γ ≫ q) V m) :
    AlgebraicGeometry.Etale ((w935692 γ W hW).inv ≫ X.homOfLE hWV ≫ c.map) := by
  have : AlgebraicGeometry.Etale c.map := c.w790410
  have : IsOpenImmersion (w935692 γ W hW).inv := inferInstance
  infer_instance

private noncomputable def w197514 {X Y : Scheme.{u}} {k : Type u} [Field k]
    (q : Y ⟶ Spec (CommRingCat.of k)) (γ : X ⟶ Y) {V W : X.Opens} (hWV : W ≤ V)
    (hW : IsOpenImmersion (W.ι ≫ γ)) {m : ℕ} (c : w624375 (γ ≫ q) V m) :
    w624375 q (w045142 γ W hW) m where
  map := (w935692 γ W hW).inv ≫ X.homOfLE hWV ≫ c.map
  w876678 := w150064 q γ hWV hW c
  w790410 := w622344 q γ hWV hW c

private theorem w489424 {X Y : Scheme.{u}} {k : Type u} [Field k]
    (q : Y ⟶ Spec (CommRingCat.of k)) (γ : X ⟶ Y) {V W : X.Opens} (hWV : W ≤ V)
    (hW : IsOpenImmersion (W.ι ≫ γ)) {m : ℕ} (c : w624375 (γ ≫ q) V m)
    (T : Finset (Fin m)) :
    (w197514 q γ hWV hW c).w230504 T
      = ((c.w230504 T).comap (X.homOfLE hWV)).comap (w935692 γ W hW).inv := by
  have e1 : ((c.w230504 T).comap (X.homOfLE hWV)).comap (w935692 γ W hW).inv
      = (c.w230504 T).comap ((w935692 γ W hW).inv ≫ X.homOfLE hWV) := by
    rw [← Scheme.IdealSheafData.comap_comp]
  have e2 : (c.w230504 T).comap ((w935692 γ W hW).inv ≫ X.homOfLE hWV)
      = (w774289 k m T).comap
          (((w935692 γ W hW).inv ≫ X.homOfLE hWV) ≫ c.map) := by
    rw [w624375.w165618, ← Scheme.IdealSheafData.comap_comp]
  have w694113 : (w774289 k m T).comap
        (((w935692 γ W hW).inv ≫ X.homOfLE hWV) ≫ c.map)
      = (w197514 q γ hWV hW c).w230504 T :=
    congrArg (fun g => (w774289 k m T).comap g)
      (Category.assoc (w935692 γ W hW).inv (X.homOfLE hWV) c.map)
  exact ((e1.trans e2).trans w694113).symm

private theorem w186221 {X Y : Scheme.{u}} (γ : X ⟶ Y) {V W : X.Opens}
    (hWV : W ≤ V) (hW : IsOpenImmersion (W.ι ≫ γ)) (J : Y.IdealSheafData) :
    w360251 J (w045142 γ W hW)
      = ((w360251 (J.comap γ) V).comap (X.homOfLE hWV)).comap
          (w935692 γ W hW).inv := by
  have hcomp : (((w935692 γ W hW).inv ≫ X.homOfLE hWV) ≫ V.ι) ≫ γ
      = (w045142 γ W hW).ι := by
    calc (((w935692 γ W hW).inv ≫ X.homOfLE hWV) ≫ V.ι) ≫ γ
        = (w935692 γ W hW).inv ≫ (X.homOfLE hWV ≫ V.ι) ≫ γ := by
          simp only [Category.assoc]
      _ = (w935692 γ W hW).inv ≫ W.ι ≫ γ := by rw [Scheme.homOfLE_ι]
      _ = (w045142 γ W hW).ι := w974757 γ W hW
  have e1 : (((J.comap γ).comap V.ι).comap (X.homOfLE hWV)).comap (w935692 γ W hW).inv
      = ((J.comap γ).comap V.ι).comap ((w935692 γ W hW).inv ≫ X.homOfLE hWV) := by
    rw [← Scheme.IdealSheafData.comap_comp]
  have e2 : ((J.comap γ).comap V.ι).comap ((w935692 γ W hW).inv ≫ X.homOfLE hWV)
      = (J.comap γ).comap (((w935692 γ W hW).inv ≫ X.homOfLE hWV) ≫ V.ι) := by
    rw [← Scheme.IdealSheafData.comap_comp]
  have w694113 : (J.comap γ).comap (((w935692 γ W hW).inv ≫ X.homOfLE hWV) ≫ V.ι)
      = J.comap ((((w935692 γ W hW).inv ≫ X.homOfLE hWV) ≫ V.ι) ≫ γ) := by
    rw [← Scheme.IdealSheafData.comap_comp]
  have w033666 : J.comap ((((w935692 γ W hW).inv ≫ X.homOfLE hWV) ≫ V.ι) ≫ γ)
      = J.comap (w045142 γ W hW).ι := by rw [hcomp]
  show J.comap (w045142 γ W hW).ι
      = (((J.comap γ).comap V.ι).comap (X.homOfLE hWV)).comap (w935692 γ W hW).inv
  exact ((e1.trans e2).trans (w694113.trans w033666)).symm

theorem w874624 {k : Type u} [Field k] (p : B ⟶ Spec (CommRingCat.of k))
    (γ : A ⟶ B) [AlgebraicGeometry.Surjective γ]
    (hγ : w266125.w976215 γ)
    (Z : B.IdealSheafData) (L : List B.IdealSheafData)
    (h : w537593 (γ ≫ p) (Z.comap γ) (L.map (fun D => D.comap γ))) :
    w537593 p Z L := by
  intro x hx
  obtain ⟨a, ha⟩ := AlgebraicGeometry.Surjective.surj (f := γ) x
  have w366542 : a ∈ (Z.comap γ).support := by
    rw [← w723165]
    refine le_trans ?_ (w924105 γ Z a)
    rw [ha]
    exact (w723165 Z x).mpr hx
  obtain ⟨V, w611282, m, c, w975834, S, hinj, hnone, hsome, w259312⟩ := h a w366542
  obtain ⟨w647341, w579842, w416294⟩ := hγ a
  have w808000 : IsOpenImmersion (w647341.ι ≫ γ) := w416294
  have hWV : V ⊓ w647341 ≤ V := inf_le_left
  have hWU : V ⊓ w647341 ≤ w647341 := inf_le_right
  have w437021 : a ∈ V ⊓ w647341 := ⟨w611282, w579842⟩
  have w630827 : (V ⊓ w647341).ι ≫ γ = A.homOfLE hWU ≫ w647341.ι ≫ γ := by
    calc (V ⊓ w647341).ι ≫ γ = (A.homOfLE hWU ≫ w647341.ι) ≫ γ := by rw [Scheme.homOfLE_ι]
      _ = A.homOfLE hWU ≫ w647341.ι ≫ γ := Category.assoc _ _ _
  have hW : IsOpenImmersion ((V ⊓ w647341).ι ≫ γ) := by
    rw [w630827]
    infer_instance
  have hmem : a ∈ Set.range ⇑(V ⊓ w647341).ι.base := by
    rw [Scheme.Opens.range_ι]
    exact w437021
  obtain ⟨w, hw⟩ := hmem
  have hxP : x ∈ w045142 γ (V ⊓ w647341) hW := by
    refine (w908131 γ (V ⊓ w647341) hW x).mpr ⟨w, ?_⟩
    have hc : ((V ⊓ w647341).ι ≫ γ).base w = γ.base ((V ⊓ w647341).ι.base w) := by simp
    rw [hc, hw, ha]
  have hlen : (L.map (fun D => D.comap γ)).length = L.length := by simp
  refine ⟨w045142 γ (V ⊓ w647341) hW, hxP, m, w197514 p γ hWV hW c, w975834, S,
    ?_, ?_, ?_, ?_⟩
  · intro i hi j hj t hti w271128
    exact hinj i (by rw [hlen]; exact hi) j (by rw [hlen]; exact hj) t hti w271128
  · intro i hi hni
    have hi' : i < (L.map (fun D => D.comap γ)).length := by rw [hlen]; exact hi
    have h2 : (L.map (fun D => D.comap γ))[i]'hi' = (L[i]'hi).comap γ := by simp
    have h1 := hnone i hi' hni
    rw [h2] at h1
    rw [w186221 γ hWV hW (L[i]'hi), h1, Scheme.IdealSheafData.comap_top,
      Scheme.IdealSheafData.comap_top]
  · intro i hi t hti
    have hi' : i < (L.map (fun D => D.comap γ)).length := by rw [hlen]; exact hi
    have h2 : (L.map (fun D => D.comap γ))[i]'hi' = (L[i]'hi).comap γ := by simp
    have h1 := hsome i hi' t hti
    rw [h2] at h1
    rw [w186221 γ hWV hW (L[i]'hi), h1, w489424]
  · rw [w186221 γ hWV hW Z, w259312, w489424]

private theorem w748699 {k : Type u} [Field k] {X : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {I : X.IdealSheafData} {m : ℕ}
    {E : List X.IdealSheafData} [AlgebraicGeometry.Smooth p]
    (t : w519411 p I m E) :
    ∀ i : ℕ, i ≤ t.length → AlgebraicGeometry.Smooth (t.proj i ≫ p) := by
  intro i
  induction i with
  | zero =>
      intro _
      rw [t.proj_zero]
      infer_instance
  | succ j ih =>
      intro hi
      have hj : j < t.length := hi
      have := ih (le_of_lt hj)
      have he : t.proj (j + 1) ≫ p = t.map j ≫ t.proj j ≫ p := by
        rw [t.w375097 j, Category.assoc]
      rw [he]
      exact w335140 (t.w164846 j hj) (t.w422292 j hj)

private theorem w174534 {k : Type u} [Field k] {X X' : Scheme.{u}}
    {q : X' ⟶ Spec (CommRingCat.of k)} {g : X' ⟶ X} {I : X.IdealSheafData} {m : ℕ}
    {E : List X.IdealSheafData} {d : w389887 X}
    (t : w519411 q (I.comap g) m (E.map fun A => A.comap g))
    (D : w462905 g t.w134221.tow129261 d.v751272) :
    ∀ (i : ℕ) (hi : i ≤ t.length), t.w801590 D i hi ≫ d.proj i = t.proj i ≫ g := by
  intro i
  induction i with
  | zero =>
      intro hi
      rw [w389887.v161519, t.proj_zero]
      exact t.w783104 D
  | succ j ih =>
      intro hi
      have hj : j < t.length := hi
      have h1 : t.w801590 D (j + 1) hi ≫ d.map j = t.map j ≫ t.w801590 D j (le_of_lt hj) :=
        t.w902337 D j hj
      have h2 : t.w801590 D j (le_of_lt hj) ≫ d.proj j = t.proj j ≫ g := ih (le_of_lt hj)
      calc t.w801590 D (j + 1) hi ≫ d.proj (j + 1)
          = t.w801590 D (j + 1) hi ≫ d.map j ≫ d.proj j := by rw [w389887.w375097]
        _ = (t.w801590 D (j + 1) hi ≫ d.map j) ≫ d.proj j := (Category.assoc _ _ _).symm
        _ = (t.map j ≫ t.w801590 D j (le_of_lt hj)) ≫ d.proj j := by rw [h1]
        _ = t.map j ≫ t.w801590 D j (le_of_lt hj) ≫ d.proj j := Category.assoc _ _ _
        _ = t.map j ≫ t.proj j ≫ g := by rw [h2]
        _ = (t.map j ≫ t.proj j) ≫ g := (Category.assoc _ _ _).symm
        _ = t.proj (j + 1) ≫ g := by rw [t.w375097 j]

private theorem w177755 {k : Type u} [Field k] [CharZero k] {X X' : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {g : X' ⟶ X}
    [AlgebraicGeometry.Smooth p] [AlgebraicGeometry.Smooth g]
    [AlgebraicGeometry.Flat g] [AlgebraicGeometry.Surjective g]
    {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData} {d : w389887 X}
    (t : w519411 (g ≫ p) (I.comap g) m (E.map fun A => A.comap g))
    (D : w462905 g t.w134221.tow129261 d.v751272)
    (hcomp : ∀ (i : ℕ) (hi : i ≤ t.length),
      w266125.w976215 (D.comp i (t.w323744 hi)))
    (i : ℕ) (hi : i < t.length)
    (hmt : t.ideal i = (d.w152738 I m i).comap (t.w801590 D i (le_of_lt hi))) :
    d.w152738 I m i ≤ d.center i ^ m := by
  have : AlgebraicGeometry.Smooth (t.proj i ≫ g ≫ p) := w748699 t i (le_of_lt hi)
  have w974735 : t.ideal i ≤ t.center i ^ m :=
    w545916 (t.proj i ≫ g ≫ p) (t.center i) (t.ideal i) (t.boundary i)
      (t.w164846 i hi) m (t.w425098 i hi)
  have : AlgebraicGeometry.Surjective (t.w801590 D i (le_of_lt hi)) :=
    t.w322370 D i (le_of_lt hi)
  have hc : (d.center i).comap (t.w801590 D i (le_of_lt hi)) = t.center i :=
    (t.w243046 D i hi).symm
  refine w191857 (t.w801590 D i (le_of_lt hi)) (hcomp i (le_of_lt hi)) _ _ ?_
  calc (d.w152738 I m i).comap (t.w801590 D i (le_of_lt hi))
      = t.ideal i := hmt.symm
    _ ≤ t.center i ^ m := w974735
    _ = ((d.center i).comap (t.w801590 D i (le_of_lt hi))) ^ m := by rw [hc]
    _ = (d.center i ^ m).comap (t.w801590 D i (le_of_lt hi)) :=
        (Scheme.IdealSheafData.w074049 (d.center i) (t.w801590 D i (le_of_lt hi)) m).symm

private theorem w263159 {k : Type u} [Field k] [CharZero k] {X X' : Scheme.{u}}
    {p : X ⟶ Spec (CommRingCat.of k)} {g : X' ⟶ X}
    [AlgebraicGeometry.Smooth p] [AlgebraicGeometry.Smooth g]
    [AlgebraicGeometry.Flat g] [AlgebraicGeometry.Surjective g]
    {I : X.IdealSheafData} {m : ℕ} {E : List X.IdealSheafData} {d : w389887 X}
    (t : w519411 (g ≫ p) (I.comap g) m (E.map fun A => A.comap g))
    (D : w462905 g t.w134221.tow129261 d.v751272)
    (w070265 : ∀ i ≤ d.length, IsLocallyNoetherian (d.obj i))
    (hcomp : ∀ (i : ℕ) (hi : i ≤ t.length),
      w266125.w976215 (D.comp i (t.w323744 hi))) :
    ∀ (i : ℕ) (hi : i ≤ t.length),
      t.ideal i = (d.w152738 I m i).comap (t.w801590 D i hi) := by
  have hlen : t.length = d.length := t.w984669 D
  intro i
  induction i with
  | zero =>
      intro hi
      have h0 : t.w801590 D 0 hi ≫ d.isoZero.hom = t.isoZero.hom ≫ g := t.w783104 D
      calc t.ideal 0 = (I.comap g).comap t.isoZero.hom := t.w263128
        _ = I.comap (t.isoZero.hom ≫ g) := by rw [← Scheme.IdealSheafData.comap_comp]
        _ = I.comap (t.w801590 D 0 hi ≫ d.isoZero.hom) := by rw [h0]
        _ = (I.comap d.isoZero.hom).comap (t.w801590 D 0 hi) := by
              rw [Scheme.IdealSheafData.comap_comp]
        _ = (d.w152738 I m 0).comap (t.w801590 D 0 hi) := by rw [w389887.w987355]
  | succ j ih =>
      intro hi
      have hj : j < t.length := hi
      have w242643 : t.ideal j = (d.w152738 I m j).comap (t.w801590 D j (le_of_lt hj)) :=
        ih (le_of_lt hj)
      have hle : d.w152738 I m j ≤ d.center j ^ m :=
        w177755 t D hcomp j hj w242643
      have w080892 : j < d.length := by rw [← hlen]; exact hj
      have w844078 : j + 1 ≤ d.length := w080892
      have : IsLocallyNoetherian (d.obj (j + 1)) := w070265 (j + 1) w844078
      obtain ⟨B, hB, -⟩ := w374717 (d.map j) (d.center j)
        (d.w152738 I m j) m (d.w422292 j w080892) hle
      have w041552 : w642662 (d.map j) (d.center j) ^ m * d.w152738 I m (j + 1)
          = (d.w152738 I m j).comap (d.map j) := d.w212573 I m j ⟨B, hB⟩
      have w672386 : t.w801590 D (j + 1) hi ≫ d.map j = t.map j ≫ t.w801590 D j (le_of_lt hj) :=
        t.w902337 D j hj
      have w647923 : w642662 (t.map j) (t.center j)
          = (w642662 (d.map j) (d.center j)).comap (t.w801590 D (j + 1) hi) :=
        t.w321143 D j hj
      have key : w642662 (t.map j) (t.center j) ^ m * t.ideal (j + 1)
          = w642662 (t.map j) (t.center j) ^ m *
              (d.w152738 I m (j + 1)).comap (t.w801590 D (j + 1) hi) := by
        calc w642662 (t.map j) (t.center j) ^ m * t.ideal (j + 1)
            = (t.ideal j).comap (t.map j) := t.w723795 j hj
          _ = ((d.w152738 I m j).comap (t.w801590 D j (le_of_lt hj))).comap (t.map j) := by
              rw [w242643]
          _ = (d.w152738 I m j).comap (t.map j ≫ t.w801590 D j (le_of_lt hj)) := by
              rw [← Scheme.IdealSheafData.comap_comp]
          _ = (d.w152738 I m j).comap (t.w801590 D (j + 1) hi ≫ d.map j) := by rw [w672386]
          _ = ((d.w152738 I m j).comap (d.map j)).comap (t.w801590 D (j + 1) hi) := by
              rw [Scheme.IdealSheafData.comap_comp]
          _ = (w642662 (d.map j) (d.center j) ^ m *
                d.w152738 I m (j + 1)).comap (t.w801590 D (j + 1) hi) := by rw [w041552]
          _ = (w642662 (d.map j) (d.center j) ^ m).comap (t.w801590 D (j + 1) hi) *
                (d.w152738 I m (j + 1)).comap (t.w801590 D (j + 1) hi) :=
              Scheme.IdealSheafData.w918994 _ _ _
          _ = ((w642662 (d.map j) (d.center j)).comap (t.w801590 D (j + 1) hi)) ^ m *
                (d.w152738 I m (j + 1)).comap (t.w801590 D (j + 1) hi) := by
              rw [Scheme.IdealSheafData.w074049]
          _ = w642662 (t.map j) (t.center j) ^ m *
                (d.w152738 I m (j + 1)).comap (t.w801590 D (j + 1) hi) := by rw [w647923]
      exact w919331
        (w861720 (t.w422292 j hj)) m key

private theorem w592066 {k : Type u} [Field k] [CharZero k]
    {X X' : Scheme.{u}} (p : X ⟶ Spec (CommRingCat.of k)) (g : X' ⟶ X)
    [AlgebraicGeometry.Smooth p] [AlgebraicGeometry.Smooth g]
    [AlgebraicGeometry.Flat g] [AlgebraicGeometry.Surjective g]
    [IsZariskiLocalAtSource (@AlgebraicGeometry.Smooth.{u})]
    (I : X.IdealSheafData) (m : ℕ) (E : List X.IdealSheafData) (d : w389887 X)
    (t : w519411 (g ≫ p) (I.comap g) m (E.map fun A => A.comap g))
    (D : w462905 g t.w134221.tow129261 d.v751272)
    (w070265 : ∀ i ≤ d.length, IsLocallyNoetherian (d.obj i))
    (w744165 : ∀ i ≤ t.length, IsLocallyNoetherian (t.obj i))
    (hcomp : ∀ (i : ℕ) (hi : i ≤ t.length),
      w266125.w976215 (D.comp i (t.w323744 hi))) :
    d.w817765 p I m E := by
  have hlen : t.length = d.length := t.w984669 D
  have w159470 : ∀ (i : ℕ) (hi : i ≤ t.length),
      t.ideal i = (d.w152738 I m i).comap (t.w801590 D i hi) :=
    w263159 t D w070265 hcomp
  have hle : ∀ i : ℕ, i < t.length → d.w152738 I m i ≤ d.center i ^ m := by
    intro i hi
    exact w177755 t D hcomp i hi (w159470 i (le_of_lt hi))
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i w759487
    have hi : i < t.length := by rw [hlen]; exact w759487
    have w653112 : i + 1 ≤ d.length := w759487
    have : IsLocallyNoetherian (d.obj (i + 1)) := w070265 (i + 1) w653112
    obtain ⟨B, hB, -⟩ := w374717 (d.map i) (d.center i)
      (d.w152738 I m i) m (d.w422292 i w759487) (hle i hi)
    exact ⟨B, hB⟩
  · intro i w759487
    have hi : i < t.length := by rw [hlen]; exact w759487
    exact w352192 (d.center i) (d.w152738 I m i) m (hle i hi)
  · intro i w759487
    have hi : i < t.length := by rw [hlen]; exact w759487
    have : AlgebraicGeometry.Surjective (t.w801590 D i (le_of_lt hi)) :=
      t.w322370 D i (le_of_lt hi)
    refine w731611 (t.w801590 D i (le_of_lt hi)) (d.proj i ≫ p) (d.center i)
      (hcomp i (le_of_lt hi)) ?_
    have hc : (d.center i).comap (t.w801590 D i (le_of_lt hi)) = t.center i :=
      (t.w243046 D i hi).symm
    have hpr : t.w801590 D i (le_of_lt hi) ≫ d.proj i ≫ p = t.proj i ≫ g ≫ p := by
      rw [← Category.assoc, w174534 t D i (le_of_lt hi), Category.assoc]
    rw [hc, hpr]
    exact t.w402044 i hi
  · intro i w759487
    have hi : i < t.length := by rw [hlen]; exact w759487
    have : AlgebraicGeometry.Surjective (t.w801590 D i (le_of_lt hi)) :=
      t.w322370 D i (le_of_lt hi)
    refine w874624 (d.proj i ≫ p) (t.w801590 D i (le_of_lt hi))
      (hcomp i (le_of_lt hi)) (d.center i) (d.w512112 E i) ?_
    have hc : (d.center i).comap (t.w801590 D i (le_of_lt hi)) = t.center i :=
      (t.w243046 D i hi).symm
    have hb : (d.w512112 E i).map (fun A => A.comap (t.w801590 D i (le_of_lt hi))) = t.boundary i :=
      (t.w285297 D w070265 w744165 i (le_of_lt hi)).symm
    have hpr : t.w801590 D i (le_of_lt hi) ≫ d.proj i ≫ p = t.proj i ≫ g ≫ p := by
      rw [← Category.assoc, w174534 t D i (le_of_lt hi), Category.assoc]
    rw [hc, hb, hpr]
    exact t.w164846 i hi

theorem w851175 (hinv : w863653.{u}) (P : ℕ → Prop)
    (w990135 : ℕ → w015599.{u}) (T : w933046.{u})
    (h : w266125.v724991 P T)
    [CharZero T.base]
    [AlgebraicGeometry.Smooth T.w011900]
    [AlgebraicGeometry.LocallyOfFiniteType T.w011900]
    [AlgebraicGeometry.Smooth (w461099.w830995 T h.valid)]
    [AlgebraicGeometry.Surjective (w461099.w830995 T h.valid)]
    [IsZariskiLocalAtSource (@AlgebraicGeometry.Smooth.{u})]
    (w616351 : w266125.w976215 (w461099.w830995 T h.valid))
    (w010808 : 1 ≤ w461099.w821039 T)
    (d : w389887 T.scheme)
    (hpb : w095652 (w461099.w830995 T h.valid)
      (w266125.w016510 hinv w990135 T h.valid).tow389887.v751272 d.v751272)
    (w070265 : ∀ i ≤ d.length, IsLocallyNoetherian (d.obj i))
    (w744165 : ∀ i ≤ (w266125.w016510 hinv w990135 T h.valid).length,
      IsLocallyNoetherian ((w266125.w016510 hinv w990135 T h.valid).obj i))
    (hcomp : ∀ D : w462905 (w461099.w830995 T h.valid)
        (w266125.w016510 hinv w990135 T h.valid).w134221.tow129261 d.v751272,
      ∀ (i : ℕ) (hi : i ≤ (w266125.w016510 hinv w990135 T h.valid).length),
        w266125.w976215
          (D.comp i ((w266125.w016510 hinv w990135 T h.valid).w323744 hi))) :
    d.w817765 T.w011900 (w461099.w029786 T h.valid)
      (w461099.w821039 T) T.boundary := by
  have : AlgebraicGeometry.Flat (w461099.w830995 T h.valid) := inferInstance
  have D : w462905 (w461099.w830995 T h.valid)
      (w266125.w016510 hinv w990135 T h.valid).w134221.tow129261 d.v751272 :=
    hpb.w071544
  exact w592066 T.w011900 (w461099.w830995 T h.valid)
    (w461099.w029786 T h.valid) (w461099.w821039 T) T.boundary d
    (w266125.w016510 hinv w990135 T h.valid) D w070265 w744165 (hcomp D)

end w947660
