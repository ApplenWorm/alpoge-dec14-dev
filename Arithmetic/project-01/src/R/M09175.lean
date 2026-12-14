import Mathlib
import R.M92452
import R.M27521
import R.M83389
import R.M17658
import R.M27649

universe u

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits

namespace w947660

theorem w718279.v661334 {X X' : Scheme.{u}} (f : X' ⟶ X) [IsIso f] :
    w718279 f (⊤ : X.IdealSheafData) := by
  refine And.intro (w638898 f) ?_
  intro W g _
  refine ExistsUnique.intro (g ≫ inv f) ?_ ?_
  · simp
  · intro a ha
    rw [← ha]
    simp

theorem w897332 (X : Scheme.{u}) : w718279 (𝟙 X) (⊤ : X.IdealSheafData) :=
  w718279.v661334 (𝟙 X)

theorem w541682 {X X' : Scheme.{u}} (e : X' ≅ X) :
    w718279 e.hom (⊤ : X.IdealSheafData) :=
  w718279.v661334 e.hom

theorem w764008 {X X' : Scheme.{u}} (f : X' ⟶ X)
    (I : X.IdealSheafData) (h : ∀ x : X', f.base x ∉ I.support) :
    I.comap f = ⊤ := by
  have hs : (I.comap f).support = ⊥ := by
    rw [Scheme.IdealSheafData.support_comap]
    refine SetLike.ext fun x => ⟨fun hx => ?_, fun hx => ?_⟩
    · exact absurd (show f.base x ∈ I.support from hx) (h x)
    · exact (show False from hx).elim
  exact (Scheme.IdealSheafData.support_eq_bot_iff _).mp hs

private theorem w878214 (X Y : Scheme.{u}) :
    ((coprod.inl : X ⟶ X ⨿ Y).ker.support : Set ↥(X ⨿ Y))
      = Set.range ⇑(coprod.inl : X ⟶ X ⨿ Y).base := by
  rw [Scheme.Hom.support_ker]
  exact (w789169 X Y).closure_eq

theorem w060718 (X Y : Scheme.{u}) :
    (coprod.inl : X ⟶ X ⨿ Y).ker.comap (coprod.inr : Y ⟶ X ⨿ Y) = ⊤ := by
  refine w764008 (coprod.inr : Y ⟶ X ⨿ Y)
    ((coprod.inl : X ⟶ X ⨿ Y).ker) ?_
  intro y hy
  have hy' : (coprod.inr : Y ⟶ X ⨿ Y).base y ∈
      ((coprod.inl : X ⟶ X ⨿ Y).ker.support : Set ↥(X ⨿ Y)) := hy
  rw [w878214 X Y] at hy'
  have h2 : (coprod.inr : Y ⟶ X ⨿ Y).base y ∈ Set.range ⇑(coprod.inr : Y ⟶ X ⨿ Y).base :=
    Set.mem_range_self y
  rw [w117945 X Y] at h2
  exact h2 hy'

theorem w167981 (X Y : Scheme.{u}) :
    (coprod.inr : Y ⟶ X ⨿ Y).ker.comap (coprod.inl : X ⟶ X ⨿ Y) = ⊤ := by
  refine w764008 (coprod.inl : X ⟶ X ⨿ Y)
    (coprod.inr : Y ⟶ X ⨿ Y).ker ?_
  intro x hmem
  have h := Scheme.Hom.support_ker (coprod.inr : Y ⟶ X ⨿ Y)
  rw [(w289594 X Y).closure_eq, w117945 X Y] at h
  have hx : (coprod.inl : X ⟶ X ⨿ Y).base x ∈ (Set.range ⇑(coprod.inl : X ⟶ X ⨿ Y).base)ᶜ := by
    rw [← h]
    exact hmem
  simp only [Set.mem_compl_iff] at hx
  exact hx (Set.mem_range_self x)

private theorem w312161 {X Y Z : Scheme.{u}} (f : Z ⟶ X) :
    Set.range ⇑(f ≫ (coprod.inl : X ⟶ X ⨿ Y)).base
      ⊆ Set.range ⇑(coprod.inl : X ⟶ X ⨿ Y).base := by
  rintro _ ⟨z, rfl⟩
  exact ⟨f.base z, by simp⟩

theorem w177595 {X Y Z : Scheme.{u}} (f : Z ⟶ X)
    [QuasiCompact (f ≫ (coprod.inl : X ⟶ X ⨿ Y))] :
    (f ≫ (coprod.inl : X ⟶ X ⨿ Y)).ker.comap (coprod.inr : Y ⟶ X ⨿ Y) = ⊤ := by
  refine w764008 (coprod.inr : Y ⟶ X ⨿ Y)
    ((f ≫ (coprod.inl : X ⟶ X ⨿ Y)).ker) ?_
  intro y hy
  have hy' : (coprod.inr : Y ⟶ X ⨿ Y).base y ∈
      ((f ≫ (coprod.inl : X ⟶ X ⨿ Y)).ker.support : Set ↥(X ⨿ Y)) := hy
  rw [Scheme.Hom.support_ker] at hy'
  have hsub : closure (Set.range ⇑(f ≫ (coprod.inl : X ⟶ X ⨿ Y)).base)
      ⊆ Set.range ⇑(coprod.inl : X ⟶ X ⨿ Y).base :=
    closure_minimal (w312161 f) (w789169 X Y)
  have h2 : (coprod.inr : Y ⟶ X ⨿ Y).base y ∈ Set.range ⇑(coprod.inr : Y ⟶ X ⨿ Y).base :=
    Set.mem_range_self y
  rw [w117945 X Y] at h2
  exact h2 (hsub hy')

theorem w165940 {X Y Z : Scheme.{u}} (f : Z ⟶ Y)
    [QuasiCompact (f ≫ (coprod.inr : Y ⟶ X ⨿ Y))] :
    (f ≫ (coprod.inr : Y ⟶ X ⨿ Y)).ker.comap (coprod.inl : X ⟶ X ⨿ Y) = ⊤ := by
  refine w764008 (coprod.inl : X ⟶ X ⨿ Y)
    ((f ≫ (coprod.inr : Y ⟶ X ⨿ Y)).ker) ?_
  intro x hmem
  have w145499 : (coprod.inl : X ⟶ X ⨿ Y).base x ∈
      ((f ≫ (coprod.inr : Y ⟶ X ⨿ Y)).ker.support : Set ↥(X ⨿ Y)) := hmem
  rw [Scheme.Hom.support_ker (f ≫ (coprod.inr : Y ⟶ X ⨿ Y))] at w145499
  have hsub : Set.range ⇑(f ≫ (coprod.inr : Y ⟶ X ⨿ Y)).base
      ⊆ Set.range ⇑(coprod.inr : Y ⟶ X ⨿ Y).base := by
    rintro w ⟨z, rfl⟩
    exact ⟨f.base z, by simp⟩
  have h2 : (coprod.inl : X ⟶ X ⨿ Y).base x ∈ Set.range ⇑(coprod.inr : Y ⟶ X ⨿ Y).base :=
    (IsClosed.closure_subset_iff (w289594 X Y)).mpr hsub w145499
  rw [w117945 X Y] at h2
  exact h2 (Set.mem_range_self x)

private theorem w840287 {A B C : Type u} [CommRing A] [CommRing B] [CommRing C]
    (φ : A →+* B) (ψ : B →+* C) (hφ : Function.Surjective φ) :
    Ideal.map φ (RingHom.ker (ψ.comp φ)) = RingHom.ker ψ := by
  rw [RingHom.ker_eq_comap_bot (ψ.comp φ), ← Ideal.comap_comap, ← RingHom.ker_eq_comap_bot]
  exact Ideal.map_comap_of_surjective φ hφ _

private theorem w394544 {A B : CommRingCat.{u}} (φ : A ⟶ B) (hφ : IsIso φ) :
    Function.Surjective (CommRingCat.Hom.hom φ) := by
  have := hφ
  intro y
  exact ⟨CommRingCat.Hom.hom (inv φ) y,
    congrArg (fun ψ : B ⟶ B => CommRingCat.Hom.hom ψ y) (IsIso.inv_hom_id φ)⟩

private theorem w124025 {W Z : Scheme.{u}} (g : W ⟶ Z) [IsOpenImmersion g]
    (V : W.Opens) (hV : IsAffineOpen V) : IsAffineOpen (g ''ᵁ V) :=
  hV.image_of_isOpenImmersion g

private theorem w527199 {W Z : Scheme.{u}} (g : W ⟶ Z) [IsOpenImmersion g]
    (V : W.Opens) : g ⁻¹ᵁ (g ''ᵁ V) = V := by
  refine TopologicalSpace.Opens.ext ?_
  show ⇑g.base ⁻¹' (⇑g.base '' (V : Set ↥W)) = (V : Set ↥W)
  exact Set.preimage_image_eq _ g.isOpenEmbedding.injective

private theorem w724646 {T W : Scheme.{u}} (f : T ⟶ W) [QuasiCompact f]
    (U : W.affineOpens) :
    f.ker.ideal U = RingHom.ker (CommRingCat.Hom.hom (f.app (U : W.Opens))) := by
  simp

private theorem w963425 {T W Z : Scheme.{u}} (f : T ⟶ W) (g : W ⟶ Z)
    (U : Z.Opens) (V : W.Opens) (hUV : g ⁻¹ᵁ U = V) (e : V ≤ g ⁻¹ᵁ U)
    (hsurj : Function.Surjective (CommRingCat.Hom.hom (g.app U))) :
    Ideal.map (CommRingCat.Hom.hom (g.appLE U V e))
        (RingHom.ker (CommRingCat.Hom.hom ((f ≫ g).app U)))
      = RingHom.ker (CommRingCat.Hom.hom (f.app V)) := by
  subst hUV
  have w759487 : g.appLE U (g ⁻¹ᵁ U) e = g.app U := by
    show g.app U ≫ W.presheaf.map (homOfLE e).op = g.app U
    have h1 : (homOfLE e).op = 𝟙 (Opposite.op (g ⁻¹ᵁ U)) := rfl
    rw [h1, W.presheaf.map_id, Category.comp_id]
  have hcomp : CommRingCat.Hom.hom ((f ≫ g).app U)
      = RingHom.comp (CommRingCat.Hom.hom (f.app (g ⁻¹ᵁ U)))
          (CommRingCat.Hom.hom (g.app U)) := rfl
  rw [w759487, hcomp]
  exact w840287 _ _ hsurj

private theorem w943121 {T W Z : Scheme.{u}} (f : T ⟶ W) (g : W ⟶ Z)
    [IsOpenImmersion g] [QuasiCompact f] [QuasiCompact (f ≫ g)] :
    (f ≫ g).ker.comap g = f.ker := by
  have key : ∀ V : W.affineOpens, ((f ≫ g).ker.comap g).ideal V = f.ker.ideal V := by
    intro V
    have hU : IsAffineOpen (g ''ᵁ (V : W.Opens)) := w124025 g (V : W.Opens) V.2
    have hpre : g ⁻¹ᵁ (g ''ᵁ (V : W.Opens)) = (V : W.Opens) :=
      w527199 g (V : W.Opens)
    have e : (V : W.Opens) ≤ g ⁻¹ᵁ (g ''ᵁ (V : W.Opens)) := hpre.ge
    have h1 : ((f ≫ g).ker.comap g).ideal V
        = Ideal.map (CommRingCat.Hom.hom (g.appLE (g ''ᵁ (V : W.Opens)) (V : W.Opens) e))
            ((f ≫ g).ker.ideal ⟨g ''ᵁ (V : W.Opens), hU⟩) :=
      Scheme.IdealSheafData.w513275 ((f ≫ g).ker) g
        ⟨g ''ᵁ (V : W.Opens), hU⟩ V e
    rw [h1, w724646 (f ≫ g) ⟨g ''ᵁ (V : W.Opens), hU⟩, w724646 f V]
    exact w963425 f g (g ''ᵁ (V : W.Opens)) (V : W.Opens) hpre e
      (w394544 (g.app (g ''ᵁ (V : W.Opens))) inferInstance)
  ext V
  rw [key V]

theorem w568833 {X Y Z : Scheme.{u}} (f : Z ⟶ X)
    [QuasiCompact f] [QuasiCompact (f ≫ (coprod.inl : X ⟶ X ⨿ Y))] :
    (f ≫ (coprod.inl : X ⟶ X ⨿ Y)).ker.comap (coprod.inl : X ⟶ X ⨿ Y) = f.ker :=
  w943121 f (coprod.inl : X ⟶ X ⨿ Y)

theorem w191187 {X Y Z : Scheme.{u}} (f : Z ⟶ Y)
    [QuasiCompact f] [QuasiCompact (f ≫ (coprod.inr : Y ⟶ X ⨿ Y))] :
    (f ≫ (coprod.inr : Y ⟶ X ⨿ Y)).ker.comap (coprod.inr : Y ⟶ X ⨿ Y) = f.ker :=
  w943121 f (coprod.inr : Y ⟶ X ⨿ Y)

private theorem w357953 {A B : Type u} [CommRing A] [CommRing B]
    (φ : A →+* B) (hφ : Function.Bijective φ) {K L : Ideal A}
    (h : Ideal.map φ K = Ideal.map φ L) : K = L := by
  have key : ∀ K' L' : Ideal A, Ideal.map φ K' = Ideal.map φ L' → K' ≤ L' := by
    intro K' L' h' x hx
    have hx' : φ x ∈ Ideal.map φ L' := by
      rw [← h']
      exact Ideal.mem_map_of_mem φ hx
    obtain ⟨y, hy, hxy⟩ := (Ideal.mem_map_iff_of_surjective φ hφ.2).mp hx'
    rwa [← hφ.1 hxy]
  exact le_antisymm (key K L h) (key L K h.symm)

private theorem v433950 {A B : CommRingCat.{u}} (φ : A ⟶ B) [IsIso φ] :
    Function.Bijective (CommRingCat.Hom.hom φ) := by
  have h3 : ∀ c : A, CommRingCat.Hom.hom (inv φ) (CommRingCat.Hom.hom φ c) = c := fun c =>
    congrArg (fun ψ : A ⟶ A => CommRingCat.Hom.hom ψ c) (IsIso.hom_inv_id φ)
  constructor
  · intro a a' h
    have h2 : CommRingCat.Hom.hom (inv φ) (CommRingCat.Hom.hom φ a)
        = CommRingCat.Hom.hom (inv φ) (CommRingCat.Hom.hom φ a') := by rw [h]
    simp only [h3] at h2
    exact h2
  · intro b
    exact ⟨CommRingCat.Hom.hom (inv φ) b,
      congrArg (fun ψ : B ⟶ B => CommRingCat.Hom.hom ψ b) (IsIso.inv_hom_id φ)⟩

private theorem w233558 {W Z : Scheme.{u}} (g : W ⟶ Z)
    [IsOpenImmersion g] (V : W.Opens) (e : V ≤ g ⁻¹ᵁ (g ''ᵁ V)) :
    Function.Bijective (CommRingCat.Hom.hom (g.appLE (g ''ᵁ V) V e)) := by
  have hpre : g ⁻¹ᵁ (g ''ᵁ V) = V := w527199 g V
  have : IsIso (homOfLE e) := ⟨homOfLE hpre.le, rfl, rfl⟩
  have : IsIso (g.appLE (g ''ᵁ V) V e) := by
    show IsIso (g.app (g ''ᵁ V) ≫ W.presheaf.map (homOfLE e).op)
    infer_instance
  exact v433950 (g.appLE (g ''ᵁ V) V e)

private theorem w613586 {W Z : Scheme.{u}} (g : W ⟶ Z) [IsOpenImmersion g]
    {I J : Z.IdealSheafData} (h : I.comap g = J.comap g) (V : ↥(W.affineOpens)) :
    I.ideal ⟨g ''ᵁ (V : W.Opens), w124025 g (V : W.Opens) V.2⟩
      = J.ideal ⟨g ''ᵁ (V : W.Opens), w124025 g (V : W.Opens) V.2⟩ := by
  have e : (V : W.Opens) ≤ g ⁻¹ᵁ (g ''ᵁ (V : W.Opens)) :=
    (w527199 g (V : W.Opens)).ge
  have h1 := Scheme.IdealSheafData.w513275 I g
    ⟨g ''ᵁ (V : W.Opens), w124025 g (V : W.Opens) V.2⟩ V e
  have h2 := Scheme.IdealSheafData.w513275 J g
    ⟨g ''ᵁ (V : W.Opens), w124025 g (V : W.Opens) V.2⟩ V e
  have h3 : (I.comap g).ideal V = (J.comap g).ideal V := by rw [h]
  rw [h1, h2] at h3
  exact w357953 _ (w233558 g (V : W.Opens) e) h3

private theorem w671043 (X : Scheme.{u}) (x : ↥X) :
    ∃ V : ↥(X.affineOpens), x ∈ ((V : X.Opens) : Set ↥X) := by
  have h : x ∈ (⨆ V : ↥(X.affineOpens), (V : X.Opens)) := by
    rw [iSup_affineOpens_eq_top X]
    exact trivial
  obtain ⟨V, hV⟩ := TopologicalSpace.Opens.mem_iSup.mp h
  exact ⟨V, SetLike.mem_coe.mpr hV⟩

theorem w419059 {X Y : Scheme.{u}} (I J : (X ⨿ Y).IdealSheafData)
    (hl : I.comap (coprod.inl : X ⟶ X ⨿ Y) = J.comap (coprod.inl : X ⟶ X ⨿ Y))
    (hr : I.comap (coprod.inr : Y ⟶ X ⨿ Y) = J.comap (coprod.inr : Y ⟶ X ⨿ Y)) :
    I = J := by
  refine Scheme.IdealSheafData.ext_of_iSup_eq_top
    (Sum.elim
      (fun V : ↥(X.affineOpens) =>
        (⟨(coprod.inl : X ⟶ X ⨿ Y) ''ᵁ (V : X.Opens),
          w124025 (coprod.inl : X ⟶ X ⨿ Y) (V : X.Opens) V.2⟩ :
            ↥((X ⨿ Y).affineOpens)))
      (fun V : ↥(Y.affineOpens) =>
        (⟨(coprod.inr : Y ⟶ X ⨿ Y) ''ᵁ (V : Y.Opens),
          w124025 (coprod.inr : Y ⟶ X ⨿ Y) (V : Y.Opens) V.2⟩ :
            ↥((X ⨿ Y).affineOpens)))) ?_ ?_
  · rw [eq_top_iff]
    intro z _
    by_cases hz : z ∈ Set.range ⇑(coprod.inl : X ⟶ X ⨿ Y).base
    · obtain ⟨x, rfl⟩ := hz
      obtain ⟨V, hV⟩ := w671043 X x
      refine TopologicalSpace.Opens.mem_iSup.mpr ⟨Sum.inl V, ?_⟩
      exact SetLike.mem_coe.mp (Set.mem_image_of_mem _ hV)
    · have hz' : z ∈ Set.range ⇑(coprod.inr : Y ⟶ X ⨿ Y).base := by
        rw [w117945 X Y]
        exact hz
      obtain ⟨y, rfl⟩ := hz'
      obtain ⟨V, hV⟩ := w671043 Y y
      refine TopologicalSpace.Opens.mem_iSup.mpr ⟨Sum.inr V, ?_⟩
      exact SetLike.mem_coe.mp (Set.mem_image_of_mem _ hV)
  · rintro (V | V)
    · exact w613586 (coprod.inl : X ⟶ X ⨿ Y) hl V
    · exact w613586 (coprod.inr : Y ⟶ X ⨿ Y) hr V

private theorem w252935 {U V W : Scheme.{u}} (f : U ⟶ V) (g : V ⟶ W) (x : U) :
    (f ≫ g).base x = g.base (f.base x) := by simp

private theorem w844581 {A B A' B' : Scheme.{u}} (p : A' ⟶ A) (q : B' ⟶ B)
    (s : PullbackCone (coprod.map p q) (coprod.inl : A ⟶ A ⨿ B)) :
    Set.range ⇑(PullbackCone.fst s).base ⊆ Set.range ⇑(coprod.inl : A' ⟶ A' ⨿ B').base := by
  rintro _ ⟨t, rfl⟩
  by_contra hmem
  have hy : (PullbackCone.fst s).base t ∈ Set.range ⇑(coprod.inr : B' ⟶ A' ⨿ B').base := by
    rw [w117945 A' B', Set.mem_compl_iff]
    exact hmem
  obtain ⟨b, hb⟩ := hy
  have e1 : (coprod.map p q).base ((PullbackCone.fst s).base t)
      = (coprod.inl : A ⟶ A ⨿ B).base ((PullbackCone.snd s).base t) := by
    have h := congrArg (fun m : s.pt ⟶ A ⨿ B => m.base t) s.condition
    simpa using h
  have w306613 : ((coprod.inr : B' ⟶ A' ⨿ B') ≫ coprod.map p q)
      = q ≫ (coprod.inr : B ⟶ A ⨿ B) := by simp
  have e2 : (coprod.map p q).base ((coprod.inr : B' ⟶ A' ⨿ B').base b)
      = (coprod.inr : B ⟶ A ⨿ B).base (q.base b) := by
    rw [← w252935, w306613, w252935]
  have key : (coprod.map p q).base ((PullbackCone.fst s).base t)
      = (coprod.map p q).base ((coprod.inr : B' ⟶ A' ⨿ B').base b) := by rw [hb]
  have hfin : (coprod.inl : A ⟶ A ⨿ B).base ((PullbackCone.snd s).base t)
      = (coprod.inr : B ⟶ A ⨿ B).base (q.base b) := by rw [← e1, key, e2]
  have w145499 : (coprod.inl : A ⟶ A ⨿ B).base ((PullbackCone.snd s).base t)
      ∈ Set.range ⇑(coprod.inr : B ⟶ A ⨿ B).base := ⟨q.base b, hfin.symm⟩
  rw [w117945 A B] at w145499
  exact w145499 ⟨(PullbackCone.snd s).base t, rfl⟩

private theorem w482906 {A B A' B' : Scheme.{u}} (p : A' ⟶ A) (q : B' ⟶ B)
    (s : PullbackCone (coprod.map p q) (coprod.inr : B ⟶ A ⨿ B)) :
    Set.range ⇑(PullbackCone.fst s).base ⊆ Set.range ⇑(coprod.inr : B' ⟶ A' ⨿ B').base := by
  rintro _ ⟨t, rfl⟩
  rw [w117945 A' B', Set.mem_compl_iff]
  intro hy
  obtain ⟨a, ha⟩ := hy
  have e1 : (coprod.map p q).base ((PullbackCone.fst s).base t)
      = (coprod.inr : B ⟶ A ⨿ B).base ((PullbackCone.snd s).base t) := by
    have h := congrArg (fun m : s.pt ⟶ A ⨿ B => m.base t) s.condition
    simpa using h
  have w959633 : ((coprod.inl : A' ⟶ A' ⨿ B') ≫ coprod.map p q)
      = p ≫ (coprod.inl : A ⟶ A ⨿ B) := by simp
  have e2 : (coprod.map p q).base ((coprod.inl : A' ⟶ A' ⨿ B').base a)
      = (coprod.inl : A ⟶ A ⨿ B).base (p.base a) := by
    rw [← w252935, w959633, w252935]
  have key : (coprod.map p q).base ((PullbackCone.fst s).base t)
      = (coprod.map p q).base ((coprod.inl : A' ⟶ A' ⨿ B').base a) := by rw [ha]
  have hfin : (coprod.inr : B ⟶ A ⨿ B).base ((PullbackCone.snd s).base t)
      = (coprod.inl : A ⟶ A ⨿ B).base (p.base a) := by rw [← e1, key, e2]
  have w145499 : (coprod.inr : B ⟶ A ⨿ B).base ((PullbackCone.snd s).base t)
      ∈ Set.range ⇑(coprod.inr : B ⟶ A ⨿ B).base := ⟨(PullbackCone.snd s).base t, rfl⟩
  rw [w117945 A B, hfin] at w145499
  exact w145499 ⟨p.base a, rfl⟩

private theorem w464539 {A B A' B' : Scheme.{u}} (p : A' ⟶ A) (q : B' ⟶ B) :
    IsPullback (coprod.inl : A' ⟶ A' ⨿ B') p (coprod.map p q) (coprod.inl : A ⟶ A ⨿ B) := by
  have hw : (coprod.inl : A' ⟶ A' ⨿ B') ≫ coprod.map p q
      = p ≫ (coprod.inl : A ⟶ A ⨿ B) := by simp
  refine IsPullback.of_isLimit' ⟨hw⟩ (PullbackCone.IsLimit.mk hw
    (fun s => IsOpenImmersion.lift (coprod.inl : A' ⟶ A' ⨿ B') (PullbackCone.fst s)
      (w844581 p q s)) ?_ ?_ ?_)
  · intro s
    simp [IsOpenImmersion.lift_fac]
  · intro s
    have hl : IsOpenImmersion.lift (coprod.inl : A' ⟶ A' ⨿ B') (PullbackCone.fst s)
        (w844581 p q s) ≫ (coprod.inl : A' ⟶ A' ⨿ B')
        = PullbackCone.fst s := by
      simp [IsOpenImmersion.lift_fac]
    have h2 : (IsOpenImmersion.lift (coprod.inl : A' ⟶ A' ⨿ B') (PullbackCone.fst s)
          (w844581 p q s) ≫ p) ≫ (coprod.inl : A ⟶ A ⨿ B)
        = PullbackCone.snd s ≫ (coprod.inl : A ⟶ A ⨿ B) := by
      rw [Category.assoc, ← hw, ← Category.assoc, hl]
      exact s.condition
    exact (cancel_mono _).mp h2
  · intro s m hm _
    have hl : IsOpenImmersion.lift (coprod.inl : A' ⟶ A' ⨿ B') (PullbackCone.fst s)
        (w844581 p q s) ≫ (coprod.inl : A' ⟶ A' ⨿ B')
        = PullbackCone.fst s := by
      simp [IsOpenImmersion.lift_fac]
    have h2 : m ≫ (coprod.inl : A' ⟶ A' ⨿ B')
        = IsOpenImmersion.lift (coprod.inl : A' ⟶ A' ⨿ B') (PullbackCone.fst s)
            (w844581 p q s) ≫ (coprod.inl : A' ⟶ A' ⨿ B') := by
      rw [hm, hl]
    exact (cancel_mono _).mp h2

private theorem w539250 {A B A' B' : Scheme.{u}} (p : A' ⟶ A) (q : B' ⟶ B) :
    IsPullback (coprod.inr : B' ⟶ A' ⨿ B') q (coprod.map p q) (coprod.inr : B ⟶ A ⨿ B) := by
  have hw : (coprod.inr : B' ⟶ A' ⨿ B') ≫ coprod.map p q
      = q ≫ (coprod.inr : B ⟶ A ⨿ B) := by simp
  refine IsPullback.of_isLimit' ⟨hw⟩ (PullbackCone.IsLimit.mk hw
    (fun s => IsOpenImmersion.lift (coprod.inr : B' ⟶ A' ⨿ B') (PullbackCone.fst s)
      (w482906 p q s)) ?_ ?_ ?_)
  · intro s
    simp [IsOpenImmersion.lift_fac]
  · intro s
    have hl : IsOpenImmersion.lift (coprod.inr : B' ⟶ A' ⨿ B') (PullbackCone.fst s)
        (w482906 p q s) ≫ (coprod.inr : B' ⟶ A' ⨿ B')
        = PullbackCone.fst s := by
      simp [IsOpenImmersion.lift_fac]
    have h2 : (IsOpenImmersion.lift (coprod.inr : B' ⟶ A' ⨿ B') (PullbackCone.fst s)
          (w482906 p q s) ≫ q) ≫ (coprod.inr : B ⟶ A ⨿ B)
        = PullbackCone.snd s ≫ (coprod.inr : B ⟶ A ⨿ B) := by
      rw [Category.assoc, ← hw, ← Category.assoc, hl]
      exact s.condition
    exact (cancel_mono _).mp h2
  · intro s m hm _
    have hl : IsOpenImmersion.lift (coprod.inr : B' ⟶ A' ⨿ B') (PullbackCone.fst s)
        (w482906 p q s) ≫ (coprod.inr : B' ⟶ A' ⨿ B')
        = PullbackCone.fst s := by
      simp [IsOpenImmersion.lift_fac]
    have h2 : m ≫ (coprod.inr : B' ⟶ A' ⨿ B')
        = IsOpenImmersion.lift (coprod.inr : B' ⟶ A' ⨿ B') (PullbackCone.fst s)
            (w482906 p q s) ≫ (coprod.inr : B' ⟶ A' ⨿ B') := by
      rw [hm, hl]
    exact (cancel_mono _).mp h2

theorem w718279.v058092 {X₁ X₂ X₁' X₂' : Scheme.{u}} {π₁ : X₁' ⟶ X₁} {π₂ : X₂' ⟶ X₂}
    {I : (X₁ ⨿ X₂).IdealSheafData}
    (h₁ : w718279 π₁ (I.comap (coprod.inl : X₁ ⟶ X₁ ⨿ X₂)))
    (h₂ : w718279 π₂ (I.comap (coprod.inr : X₂ ⟶ X₁ ⨿ X₂))) :
    w718279 (coprod.map π₁ π₂) I := by
  have hb₁ : w718279 (pullback.snd (coprod.map π₁ π₂) (coprod.inl : X₁ ⟶ X₁ ⨿ X₂))
      (I.comap (coprod.inl : X₁ ⟶ X₁ ⨿ X₂)) := by
    have hpb := w464539 π₁ π₂
    have hfac : hpb.isoPullback.symm.hom ≫ π₁
        = pullback.snd (coprod.map π₁ π₂) (coprod.inl : X₁ ⟶ X₁ ⨿ X₂) := by
      rw [Iso.symm_hom, Iso.inv_comp_eq]
      exact hpb.isoPullback_hom_snd.symm
    have hbl := h₁.w361433 hpb.isoPullback.symm
    rwa [hfac] at hbl
  have hb₂ : w718279 (pullback.snd (coprod.map π₁ π₂) (coprod.inr : X₂ ⟶ X₁ ⨿ X₂))
      (I.comap (coprod.inr : X₂ ⟶ X₁ ⨿ X₂)) := by
    have hpb := w539250 π₁ π₂
    have hfac : hpb.isoPullback.symm.hom ≫ π₂
        = pullback.snd (coprod.map π₁ π₂) (coprod.inr : X₂ ⟶ X₁ ⨿ X₂) := by
      rw [Iso.symm_hom, Iso.inv_comp_eq]
      exact hpb.isoPullback_hom_snd.symm
    have hbl := h₂.w361433 hpb.isoPullback.symm
    rwa [hfac] at hbl
  have w642795 : ∀ b : Bool, IsOpenImmersion
      (Bool.rec (motive := fun b : Bool => (cond b X₁ X₂) ⟶ X₁ ⨿ X₂)
        (coprod.inr : X₂ ⟶ X₁ ⨿ X₂) (coprod.inl : X₁ ⟶ X₁ ⨿ X₂) b) := by
    intro b
    cases b
    · exact (inferInstance : IsOpenImmersion (coprod.inr : X₂ ⟶ X₁ ⨿ X₂))
    · exact (inferInstance : IsOpenImmersion (coprod.inl : X₁ ⟶ X₁ ⨿ X₂))
  refine w718279.w834624 (coprod.map π₁ π₂) I
    (fun b : Bool => cond b X₁ X₂)
    (Bool.rec (motive := fun b : Bool => (cond b X₁ X₂) ⟶ X₁ ⨿ X₂)
      (coprod.inr : X₂ ⟶ X₁ ⨿ X₂) (coprod.inl : X₁ ⟶ X₁ ⨿ X₂)) ?_ ?_
  · intro x
    by_cases hx : x ∈ Set.range ⇑(coprod.inl : X₁ ⟶ X₁ ⨿ X₂).base
    · exact ⟨true, hx⟩
    · refine ⟨false, ?_⟩
      have hx' : x ∈ Set.range ⇑(coprod.inr : X₂ ⟶ X₁ ⨿ X₂).base := by
        rw [w117945 X₁ X₂]
        exact hx
      exact hx'
  · intro b
    cases b
    · exact hb₂
    · exact hb₁

private theorem w633469 {A B : Scheme.{u}} (z : ↥(A ⨿ B)) :
    (∃ x, (coprod.inl : A ⟶ A ⨿ B).base x = z) ∨
      (∃ y, (coprod.inr : B ⟶ A ⨿ B).base y = z) := by
  by_cases hz : z ∈ Set.range ⇑(coprod.inl : A ⟶ A ⨿ B).base
  · exact Or.inl (Set.mem_range.mp hz)
  · refine Or.inr (Set.mem_range.mp ?_)
    rw [w117945 A B]
    exact hz

private theorem w148777 {X A B : Scheme.{u}} (a : A ⟶ X) (b : B ⟶ X) (x : ↥A) :
    (coprod.desc a b).base ((coprod.inl : A ⟶ A ⨿ B).base x) = a.base x := by
  rw [← w252935, coprod.inl_desc]

private theorem w713623 {X A B : Scheme.{u}} (a : A ⟶ X) (b : B ⟶ X) (y : ↥B) :
    (coprod.desc a b).base ((coprod.inr : B ⟶ A ⨿ B).base y) = b.base y := by
  rw [← w252935, coprod.inr_desc]

private theorem w072367 {X A B : Scheme.{u}} (a : A ⟶ X) (b : B ⟶ X) (W : Set ↥X) :
    ⇑(coprod.desc a b).base ⁻¹' W
      = ⇑(coprod.inl : A ⟶ A ⨿ B).base '' (⇑a.base ⁻¹' W)
        ∪ ⇑(coprod.inr : B ⟶ A ⨿ B).base '' (⇑b.base ⁻¹' W) := by
  ext z
  constructor
  · intro hz
    have hz' : (coprod.desc a b).base z ∈ W := hz
    rcases w633469 z with ⟨x, hx⟩ | ⟨y, hy⟩
    · subst hx
      refine Or.inl ⟨x, ?_, rfl⟩
      refine Set.mem_preimage.mpr ?_
      rw [← w148777 a b x]
      exact hz'
    · subst hy
      refine Or.inr ⟨y, ?_, rfl⟩
      refine Set.mem_preimage.mpr ?_
      rw [← w713623 a b y]
      exact hz'
  · rintro (⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩)
    · refine Set.mem_preimage.mpr ?_
      rw [w148777]
      exact Set.mem_preimage.mp hx
    · refine Set.mem_preimage.mpr ?_
      rw [w713623]
      exact Set.mem_preimage.mp hy

private theorem w683717 {X A B : Scheme.{u}} (a : A ⟶ X) (b : B ⟶ X)
    (W : Set ↥(A ⨿ B)) :
    ⇑(coprod.desc a b).base '' W
      = ⇑a.base '' (⇑(coprod.inl : A ⟶ A ⨿ B).base ⁻¹' W)
        ∪ ⇑b.base '' (⇑(coprod.inr : B ⟶ A ⨿ B).base ⁻¹' W) := by
  ext p
  constructor
  · rintro ⟨z, w925840, rfl⟩
    rcases w633469 z with ⟨x, hx⟩ | ⟨y, hy⟩
    · subst hx
      exact Or.inl ⟨x, Set.mem_preimage.mpr w925840, (w148777 a b x).symm⟩
    · subst hy
      exact Or.inr ⟨y, Set.mem_preimage.mpr w925840, (w713623 a b y).symm⟩
  · rintro (⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩)
    · exact ⟨(coprod.inl : A ⟶ A ⨿ B).base x, Set.mem_preimage.mp hx, w148777 a b x⟩
    · exact ⟨(coprod.inr : B ⟶ A ⨿ B).base y, Set.mem_preimage.mp hy, w713623 a b y⟩

private theorem w226552 {X A B : Scheme.{u}} (a : A ⟶ X) (b : B ⟶ X)
    [IsOpenImmersion a] [IsOpenImmersion b]
    (hd : ∀ (x : ↥A) (y : ↥B), a.base x ≠ b.base y) :
    Topology.IsOpenEmbedding ⇑(coprod.desc a b).base := by
  have hcont : Continuous ⇑(coprod.desc a b).base := by
    rw [continuous_def]
    intro W hW
    rw [w072367 a b W]
    exact ((coprod.inl : A ⟶ A ⨿ B).isOpenEmbedding.isOpenMap _
        (hW.preimage a.isOpenEmbedding.continuous)).union
      ((coprod.inr : B ⟶ A ⨿ B).isOpenEmbedding.isOpenMap _
        (hW.preimage b.isOpenEmbedding.continuous))
  have hopen : IsOpenMap ⇑(coprod.desc a b).base := by
    intro W hW
    rw [w683717 a b W]
    exact (a.isOpenEmbedding.isOpenMap _
        (hW.preimage (coprod.inl : A ⟶ A ⨿ B).isOpenEmbedding.continuous)).union
      (b.isOpenEmbedding.isOpenMap _
        (hW.preimage (coprod.inr : B ⟶ A ⨿ B).isOpenEmbedding.continuous))
  have hinj : Function.Injective ⇑(coprod.desc a b).base := by
    intro z z' w808970
    rcases w633469 z with ⟨x, rfl⟩ | ⟨x, rfl⟩ <;>
      rcases w633469 z' with ⟨y, rfl⟩ | ⟨y, rfl⟩
    · rw [w148777, w148777] at w808970
      rw [a.isOpenEmbedding.injective w808970]
    · rw [w148777, w713623] at w808970
      exact absurd w808970 (hd x y)
    · rw [w713623, w148777] at w808970
      exact absurd w808970.symm (hd y x)
    · rw [w713623, w713623] at w808970
      rw [b.isOpenEmbedding.injective w808970]
  exact Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap hcont hinj hopen

private theorem w616236 {P Q R : Scheme.{u}} (f : P ⟶ Q) (g : Q ⟶ R) (p : ↥P) :
    (f ≫ g).stalkMap p = g.stalkMap (f.base p) ≫ f.stalkMap p :=
  Scheme.Hom.stalkMap_comp f g p

private theorem w081128 {P Q R : CommRingCat.{u}} (φ : P ⟶ Q) (ψ : Q ⟶ R)
    (hψ : IsIso ψ) (hc : IsIso (φ ≫ ψ)) : IsIso φ := by
  have := hψ
  have := hc
  refine ⟨⟨ψ ≫ inv (φ ≫ ψ), ?_, ?_⟩⟩
  · rw [← Category.assoc, IsIso.hom_inv_id]
  · have hmono : ((ψ ≫ inv (φ ≫ ψ)) ≫ φ) ≫ ψ = 𝟙 Q ≫ ψ := by
      simp
    exact (cancel_mono ψ).mp hmono

private theorem w647780 {X A B : Scheme.{u}} (a : A ⟶ X) (b : B ⟶ X)
    [IsOpenImmersion a] [IsOpenImmersion b] (z : ↥(A ⨿ B)) :
    IsIso ((coprod.desc a b).stalkMap z) := by
  rcases w633469 z with ⟨x, rfl⟩ | ⟨y, rfl⟩
  · have h0 : IsIso (((coprod.inl : A ⟶ A ⨿ B) ≫ coprod.desc a b).stalkMap x) := by
      rw [coprod.inl_desc]
      infer_instance
    rw [w616236] at h0
    exact w081128
      ((coprod.desc a b).stalkMap ((coprod.inl : A ⟶ A ⨿ B).base x))
      ((coprod.inl : A ⟶ A ⨿ B).stalkMap x) inferInstance h0
  · have h0 : IsIso (((coprod.inr : B ⟶ A ⨿ B) ≫ coprod.desc a b).stalkMap y) := by
      rw [coprod.inr_desc]
      infer_instance
    rw [w616236] at h0
    exact w081128
      ((coprod.desc a b).stalkMap ((coprod.inr : B ⟶ A ⨿ B).base y))
      ((coprod.inr : B ⟶ A ⨿ B).stalkMap y) inferInstance h0

private theorem w407819 {X A B : Scheme.{u}} (a : A ⟶ X) (b : B ⟶ X)
    [IsOpenImmersion a] [IsOpenImmersion b]
    (hd : ∀ (x : ↥A) (y : ↥B), a.base x ≠ b.base y) :
    IsOpenImmersion (coprod.desc a b) := by
  rw [IsOpenImmersion.iff_isIso_stalkMap]
  exact ⟨w226552 a b hd, w647780 a b⟩

private theorem w667843 {X A B : Scheme.{u}} (a : A ⟶ X) (b : B ⟶ X)
    [IsOpenImmersion a] [IsOpenImmersion b]
    (hd : ∀ (x : ↥A) (y : ↥B), a.base x ≠ b.base y)
    (hc : ∀ z : ↥X, (∃ x, a.base x = z) ∨ (∃ y, b.base y = z)) :
    IsIso (coprod.desc a b) := by
  have w642795 : IsOpenImmersion (coprod.desc a b) := w407819 a b hd
  have hsurj : ∀ p : ↥X, p ∈ Set.range ⇑(coprod.desc a b).base := by
    intro p
    rcases hc p with ⟨x, rfl⟩ | ⟨y, rfl⟩
    · exact ⟨(coprod.inl : A ⟶ A ⨿ B).base x, w148777 a b x⟩
    · exact ⟨(coprod.inr : B ⟶ A ⨿ B).base y, w713623 a b y⟩
  obtain ⟨g, hg⟩ : ∃ g : X ⟶ A ⨿ B, g ≫ coprod.desc a b = 𝟙 X := by
    refine ⟨IsOpenImmersion.lift (coprod.desc a b) (𝟙 X) ?_, ?_⟩
    · intro p _
      exact hsurj p
    · exact IsOpenImmersion.lift_fac _ _ _
  refine ⟨⟨g, ?_, hg⟩⟩
  refine (cancel_mono (coprod.desc a b)).mp ?_
  rw [Category.assoc, hg, Category.comp_id, Category.id_comp]

theorem w818801 {X : Scheme.{u}} (U V : X.Opens) (h : IsCompl U V) :
    IsIso (coprod.desc U.ι V.ι) := by
  have w204459 : Set.range ⇑U.ι.base = (U : Set ↥X) := by simp
  have w433663 : Set.range ⇑V.ι.base = (V : Set ↥X) := by simp
  refine w667843 U.ι V.ι ?_ ?_
  · intro x y hxy
    have hxU : U.ι.base x ∈ (U : Set ↥X) := by
      rw [← w204459]
      exact Set.mem_range_self x
    have hyV : V.ι.base y ∈ (V : Set ↥X) := by
      rw [← w433663]
      exact Set.mem_range_self y
    rw [hxy] at hxU
    have hmem : V.ι.base y ∈ (U : Set ↥X) ∩ (V : Set ↥X) := ⟨hxU, hyV⟩
    have w145499 : V.ι.base y ∈ ((U ⊓ V : X.Opens) : Set ↥X) := by simpa using hmem
    rw [h.inf_eq_bot] at w145499
    simp at w145499
  · intro z
    have hz2 : z ∈ (U : Set ↥X) ∪ (V : Set ↥X) := by
      have hz : z ∈ ((U ⊔ V : X.Opens) : Set ↥X) := by
        rw [h.sup_eq_top]
        simp
      simpa using hz
    rcases hz2 with w453528 | hzV
    · refine Or.inl ?_
      rw [← w204459] at w453528
      exact Set.mem_range.mp w453528
    · refine Or.inr ?_
      rw [← w433663] at hzV
      exact Set.mem_range.mp hzV

private theorem w846279 {X : Scheme.{u}} {U V : X.Opens} (h : IsCompl U V)
    (x : ↥X) (hU : x ∈ Set.range ⇑U.ι.base) (hV : x ∈ Set.range ⇑V.ι.base) : False := by
  rw [Scheme.Opens.range_ι] at hU
  rw [Scheme.Opens.range_ι] at hV
  have h1 : U ⊓ V = ⊥ := h.inf_eq_bot
  have h2 : x ∈ ((U ⊓ V : X.Opens) : Set ↥X) := by
    simp only [TopologicalSpace.Opens.coe_inf, Set.mem_inter_iff]
    exact ⟨hU, hV⟩
  rw [h1] at h2
  simp at h2

private theorem w470398 {X A F : Scheme.{u}} (f : A ⟶ X)
    (g : F ⟶ X) {U V : X.Opens} (h : IsCompl U V)
    (hg : Set.range ⇑g.base ⊆ Set.range ⇑V.ι.base)
    (s : PullbackCone (coprod.desc f g) U.ι) :
    Set.range ⇑(PullbackCone.fst s).base ⊆ Set.range ⇑(coprod.inl : A ⟶ A ⨿ F).base := by
  rintro _ ⟨t, rfl⟩
  by_contra hmem
  have hy : (PullbackCone.fst s).base t ∈ Set.range ⇑(coprod.inr : F ⟶ A ⨿ F).base := by
    rw [w117945 A F, Set.mem_compl_iff]
    exact hmem
  obtain ⟨b, hb⟩ := hy
  have e1 : (coprod.desc f g).base ((PullbackCone.fst s).base t)
      = U.ι.base ((PullbackCone.snd s).base t) := by
    have hc := congrArg (fun m : s.pt ⟶ X => m.base t) s.condition
    simpa using hc
  have e2 : (coprod.desc f g).base ((coprod.inr : F ⟶ A ⨿ F).base b) = g.base b := by
    rw [← w252935, coprod.inr_desc]
  have hfin : U.ι.base ((PullbackCone.snd s).base t) = g.base b := by
    rw [← e1, ← hb]
    exact e2
  have w264864 : U.ι.base ((PullbackCone.snd s).base t) ∈ Set.range ⇑V.ι.base := by
    rw [hfin]
    exact hg (Set.mem_range_self b)
  exact w846279 h (U.ι.base ((PullbackCone.snd s).base t))
    (Set.mem_range_self _) w264864

private theorem w059275 {X A F : Scheme.{u}} (f : A ⟶ X) (g : F ⟶ X)
    {U V : X.Opens} (h : IsCompl U V)
    (hf : Set.range ⇑f.base ⊆ Set.range ⇑U.ι.base)
    (hg : Set.range ⇑g.base ⊆ Set.range ⇑V.ι.base) :
    IsPullback (coprod.inl : A ⟶ A ⨿ F) (IsOpenImmersion.lift U.ι f hf)
      (coprod.desc f g) U.ι := by
  have hw : (coprod.inl : A ⟶ A ⨿ F) ≫ coprod.desc f g
      = IsOpenImmersion.lift U.ι f hf ≫ U.ι := by
    rw [coprod.inl_desc, IsOpenImmersion.lift_fac]
  refine IsPullback.of_isLimit' ⟨hw⟩ (PullbackCone.IsLimit.mk hw
    (fun s => IsOpenImmersion.lift (coprod.inl : A ⟶ A ⨿ F) (PullbackCone.fst s)
      (w470398 f g h hg s)) ?_ ?_ ?_)
  · intro s
    simp [IsOpenImmersion.lift_fac]
  · intro s
    have hl : IsOpenImmersion.lift (coprod.inl : A ⟶ A ⨿ F) (PullbackCone.fst s)
        (w470398 f g h hg s) ≫ (coprod.inl : A ⟶ A ⨿ F)
        = PullbackCone.fst s := by
      simp [IsOpenImmersion.lift_fac]
    have h2 : (IsOpenImmersion.lift (coprod.inl : A ⟶ A ⨿ F) (PullbackCone.fst s)
          (w470398 f g h hg s) ≫
            IsOpenImmersion.lift U.ι f hf) ≫ U.ι
        = PullbackCone.snd s ≫ U.ι := by
      rw [Category.assoc, ← hw, ← Category.assoc, hl]
      exact s.condition
    exact (cancel_mono _).mp h2
  · intro s m hm _
    have hl : IsOpenImmersion.lift (coprod.inl : A ⟶ A ⨿ F) (PullbackCone.fst s)
        (w470398 f g h hg s) ≫ (coprod.inl : A ⟶ A ⨿ F)
        = PullbackCone.fst s := by
      simp [IsOpenImmersion.lift_fac]
    have h2 : m ≫ (coprod.inl : A ⟶ A ⨿ F)
        = IsOpenImmersion.lift (coprod.inl : A ⟶ A ⨿ F) (PullbackCone.fst s)
            (w470398 f g h hg s) ≫ (coprod.inl : A ⟶ A ⨿ F) := by
      rw [hm, hl]
    exact (cancel_mono _).mp h2

theorem w349348 {X A F : Scheme.{u}} (f : A ⟶ X) (g : F ⟶ X)
    {U V : X.Opens} (h : IsCompl U V)
    (hf : Set.range ⇑f.base ⊆ Set.range ⇑U.ι.base)
    (hg : Set.range ⇑g.base ⊆ Set.range ⇑V.ι.base) :
    ∃ e : pullback (coprod.desc f g) U.ι ≅ A,
      e.hom ≫ IsOpenImmersion.lift U.ι f hf
          = pullback.snd (coprod.desc f g) U.ι ∧
        e.inv ≫ pullback.fst (coprod.desc f g) U.ι = (coprod.inl : A ⟶ A ⨿ F) := by
  have hpb := w059275 f g h hf hg
  refine ⟨hpb.isoPullback.symm, ?_, ?_⟩
  · rw [Iso.symm_hom, Iso.inv_comp_eq]
    exact hpb.isoPullback_hom_snd.symm
  · rw [Iso.symm_inv]
    exact hpb.isoPullback_hom_fst

private theorem w933616 {X : Scheme.{u}} (U : X.Opens) :
    Set.range ⇑U.ι.base = (U : Set ↥X) := by
  simp

private theorem w521106 {X : Scheme.{u}} {U V : X.Opens} (h : IsCompl U V)
    (x : ↥X) (hU : x ∈ (U : Set ↥X)) (hV : x ∈ (V : Set ↥X)) : False := by
  have h1 : U ⊓ V = ⊥ := h.inf_eq_bot
  have h2 : ((U ⊓ V : X.Opens) : Set ↥X) = ((⊥ : X.Opens) : Set ↥X) := by rw [h1]
  have hd : (U : Set ↥X) ∩ (V : Set ↥X) = (∅ : Set ↥X) := by simpa using h2
  have hx : x ∈ (∅ : Set ↥X) := by
    rw [← hd]
    exact ⟨hU, hV⟩
  simp at hx

private theorem w888423 {X A F : Scheme.{u}} (f : A ⟶ X)
    (g : F ⟶ X) {U V : X.Opens} (h : IsCompl U V)
    (hf : Set.range ⇑f.base ⊆ Set.range ⇑U.ι.base)
    (s : PullbackCone (coprod.desc f g) V.ι) :
    Set.range ⇑(PullbackCone.fst s).base ⊆ Set.range ⇑(coprod.inr : F ⟶ A ⨿ F).base := by
  rintro _ ⟨t, rfl⟩
  rw [w117945 A F, Set.mem_compl_iff]
  rintro ⟨a, ha⟩
  have hc := congrArg (fun m : s.pt ⟶ X => m.base t) s.condition
  have e1 : (coprod.desc f g).base ((PullbackCone.fst s).base t)
      = V.ι.base ((PullbackCone.snd s).base t) := by
    rw [← w252935, ← w252935]
    exact hc
  have hd : (coprod.inl : A ⟶ A ⨿ F) ≫ coprod.desc f g = f := coprod.inl_desc f g
  have e2 : (coprod.desc f g).base ((coprod.inl : A ⟶ A ⨿ F).base a) = f.base a := by
    rw [← w252935, hd]
  have w741467 : f.base a = V.ι.base ((PullbackCone.snd s).base t) := by
    rw [← e2, ha, e1]
  refine w521106 h (f.base a) ?_ ?_
  · rw [← w933616 U]
    exact hf (Set.mem_range_self a)
  · rw [w741467, ← w933616 V]
    exact Set.mem_range_self _

private theorem w285180 {X A F : Scheme.{u}} (f : A ⟶ X) (g : F ⟶ X)
    {U V : X.Opens} (h : IsCompl U V)
    (hf : Set.range ⇑f.base ⊆ Set.range ⇑U.ι.base)
    (hg : Set.range ⇑g.base ⊆ Set.range ⇑V.ι.base) :
    IsPullback (coprod.inr : F ⟶ A ⨿ F) (IsOpenImmersion.lift V.ι g hg)
      (coprod.desc f g) V.ι := by
  have hinr : (coprod.inr : F ⟶ A ⨿ F) ≫ coprod.desc f g = g := coprod.inr_desc f g
  have w420671 : IsOpenImmersion.lift V.ι g hg ≫ V.ι = g :=
    IsOpenImmersion.lift_fac V.ι g hg
  have hw : (coprod.inr : F ⟶ A ⨿ F) ≫ coprod.desc f g
      = IsOpenImmersion.lift V.ι g hg ≫ V.ι := hinr.trans w420671.symm
  refine IsPullback.of_isLimit' ⟨hw⟩ (PullbackCone.IsLimit.mk hw
    (fun s => IsOpenImmersion.lift (coprod.inr : F ⟶ A ⨿ F) (PullbackCone.fst s)
      (w888423 f g h hf s)) ?_ ?_ ?_)
  · intro s
    simp [IsOpenImmersion.lift_fac]
  · intro s
    have hl : IsOpenImmersion.lift (coprod.inr : F ⟶ A ⨿ F) (PullbackCone.fst s)
        (w888423 f g h hf s) ≫ (coprod.inr : F ⟶ A ⨿ F)
        = PullbackCone.fst s := by
      simp [IsOpenImmersion.lift_fac]
    have h2 : (IsOpenImmersion.lift (coprod.inr : F ⟶ A ⨿ F) (PullbackCone.fst s)
          (w888423 f g h hf s) ≫
            IsOpenImmersion.lift V.ι g hg) ≫ V.ι
        = PullbackCone.snd s ≫ V.ι := by
      rw [Category.assoc, ← hw, ← Category.assoc, hl]
      exact s.condition
    exact (cancel_mono _).mp h2
  · intro s m hm _
    have hl : IsOpenImmersion.lift (coprod.inr : F ⟶ A ⨿ F) (PullbackCone.fst s)
        (w888423 f g h hf s) ≫ (coprod.inr : F ⟶ A ⨿ F)
        = PullbackCone.fst s := by
      simp [IsOpenImmersion.lift_fac]
    have h2 : m ≫ (coprod.inr : F ⟶ A ⨿ F)
        = IsOpenImmersion.lift (coprod.inr : F ⟶ A ⨿ F) (PullbackCone.fst s)
            (w888423 f g h hf s) ≫ (coprod.inr : F ⟶ A ⨿ F) := by
      rw [hm, hl]
    exact (cancel_mono _).mp h2

theorem w173477 {X A F : Scheme.{u}} (f : A ⟶ X) (g : F ⟶ X)
    {U V : X.Opens} (h : IsCompl U V)
    (hf : Set.range ⇑f.base ⊆ Set.range ⇑U.ι.base)
    (hg : Set.range ⇑g.base ⊆ Set.range ⇑V.ι.base) :
    ∃ e : pullback (coprod.desc f g) V.ι ≅ F,
      e.hom ≫ IsOpenImmersion.lift V.ι g hg
          = pullback.snd (coprod.desc f g) V.ι ∧
        e.inv ≫ pullback.fst (coprod.desc f g) V.ι = (coprod.inr : F ⟶ A ⨿ F) := by
  have hpb := w285180 f g h hf hg
  refine ⟨hpb.isoPullback.symm, ?_, ?_⟩
  · rw [Iso.symm_hom, Iso.inv_comp_eq]
    exact hpb.isoPullback_hom_snd.symm
  · rw [Iso.symm_inv]
    exact hpb.isoPullback_hom_fst

theorem w718279.w600862 {X X' X'' : Scheme.{u}} {π : X'' ⟶ X'} {e : X' ⟶ X} [IsIso e]
    {I : X.IdealSheafData} (h : w718279 π (I.comap e)) : w718279 (π ≫ e) I := by
  refine ⟨?_, ?_⟩
  · rw [Scheme.IdealSheafData.comap_comp]
    exact h.1
  · intro W g hg
    have key : (I.comap e).comap (g ≫ inv e) = I.comap g := by
      rw [← Scheme.IdealSheafData.comap_comp, Category.assoc, IsIso.inv_hom_id,
        Category.comp_id]
    obtain ⟨k, hk, hk'⟩ := h.2 W (g ≫ inv e) (by rw [key]; exact hg)
    refine ⟨k, ?_, ?_⟩
    · show k ≫ π ≫ e = g
      rw [← Category.assoc, hk, Category.assoc, IsIso.inv_hom_id, Category.comp_id]
    · intro m hm
      have hm' : m ≫ π ≫ e = g := hm
      refine hk' m ?_
      show m ≫ π = g ≫ inv e
      rw [← hm', Category.assoc, Category.assoc, IsIso.hom_inv_id, Category.comp_id]

private theorem w308302 : IsZariskiLocalAtSource (@Smooth.{u}) :=
  @HasRingHomProperty.instIsZariskiLocalAtSource (@Smooth.{u}) RingHom.Smooth inferInstance

theorem w310599 {X A B : Scheme.{u}} (f : A ⟶ X) (g : B ⟶ X)
    (hf : Smooth f) (hg : Smooth g) : Smooth (coprod.desc f g) := by
  refine w308302.of_openCover (coprodOpenCover.{u, u} A B) ?_
  intro i
  cases i with
  | inl _ =>
      show Smooth ((coprod.inl : A ⟶ A ⨿ B) ≫ coprod.desc f g)
      rw [coprod.inl_desc]
      exact hf
  | inr _ =>
      show Smooth ((coprod.inr : B ⟶ A ⨿ B) ≫ coprod.desc f g)
      rw [coprod.inr_desc]
      exact hg

theorem w654538 {X A B : Scheme.{u}} (f : A ⟶ X) (g : B ⟶ X)
    [IsProper f] [IsProper g] : IsProper (coprod.desc f g) := by
  have w428092 : IsProper (coprod.map f g) := by
    refine MorphismProperty.IsLocalAtTarget.of_forall_pullbackSnd
      (K := Scheme.zariskiPrecoverage)
      (R := (coprodOpenCover.{u, u} X X).presieve₀)
      ((coprodOpenCover.{u, u} X X).mem₀) ?_
    intro _ _ _ hq
    obtain ⟨i⟩ := hq
    cases i with
    | inl _ =>
        have hsq := w464539 f g
        have hfac : hsq.isoPullback.symm.hom ≫ f
            = pullback.snd (coprod.map f g) (coprod.inl : X ⟶ X ⨿ X) := by
          rw [Iso.symm_hom, Iso.inv_comp_eq]
          exact hsq.isoPullback_hom_snd.symm
        have hP : IsProper (hsq.isoPullback.symm.hom ≫ f) := inferInstance
        rw [hfac] at hP
        exact hP
    | inr _ =>
        have hsq := w539250 f g
        have hfac : hsq.isoPullback.symm.hom ≫ g
            = pullback.snd (coprod.map f g) (coprod.inr : X ⟶ X ⨿ X) := by
          rw [Iso.symm_hom, Iso.inv_comp_eq]
          exact hsq.isoPullback_hom_snd.symm
        have hP : IsProper (hsq.isoPullback.symm.hom ≫ g) := inferInstance
        rw [hfac] at hP
        exact hP
  have hfin : AlgebraicGeometry.IsFinite (coprod.desc (𝟙 X) (𝟙 X)) := inferInstance
  have hnab : IsProper (coprod.desc (𝟙 X) (𝟙 X)) := by
    constructor
  have h : coprod.desc f g = coprod.map f g ≫ coprod.desc (𝟙 X) (𝟙 X) := by
    refine coprod.hom_ext ?_ ?_ <;> simp
  rw [h]
  infer_instance

private theorem w196194 {X : Scheme.{u}} [IsEmpty ↥X] {V : X.Opens}
    (hV : IsAffineOpen V) : Subsingleton ↥(X.presheaf.obj (Opposite.op V)) := by
  by_contra hcon
  have : Nontrivial ↥(X.presheaf.obj (Opposite.op V)) :=
    not_subsingleton_iff_nontrivial.mp hcon
  obtain ⟨p⟩ : Nonempty (PrimeSpectrum ↥(X.presheaf.obj (Opposite.op V))) := inferInstance
  exact IsEmpty.false (hV.fromSpec.base p)

private theorem w992268 (R S : Type u) [CommRing R] [CommRing S]
    [Algebra R S] [Subsingleton S] : Algebra.Smooth R S := by
  have hloc : IsLocalization.Away (0 : R) S :=
    { map_units := fun y => ⟨1, Subsingleton.elim _ _⟩
      surj := fun z => ⟨⟨0, 1⟩, Subsingleton.elim _ _⟩
      exists_of_eq := fun _ => ⟨⟨0, Submonoid.mem_powers 0⟩, by simp⟩ }
  exact ⟨Algebra.FormallySmooth.of_isLocalization (Submonoid.powers (0 : R)),
    IsLocalization.Away.finitePresentation (0 : R)⟩

private theorem w783393 {R S : Type u} [CommRing R] [CommRing S]
    (hS : Subsingleton S) (φ : R →+* S) : RingHom.Smooth φ :=
  @w992268 R S _ _ φ.toAlgebra hS

theorem w230380 {X Y : Scheme.{u}} (f : X ⟶ Y) [IsEmpty ↥X] : Smooth f := by
  constructor
  intro U _ V hV e
  exact w783393 (w196194 hV)
    (CommRingCat.Hom.hom (Scheme.Hom.appLE f U V e))

private theorem w558352 {A B : Type u} [TopologicalSpace A]
    [TopologicalSpace B] [IsEmpty A] (g : A → B) : Topology.IsClosedEmbedding g := by
  have hcont : Continuous g := by
    rw [continuous_def]
    intro s _
    rw [Set.eq_empty_of_isEmpty (g ⁻¹' s)]
    exact isOpen_empty
  have hopen : IsOpenMap g := by
    intro s _
    rw [Set.image_eq_empty.mpr (Set.eq_empty_of_isEmpty s)]
    exact isOpen_empty
  have hinj : Function.Injective g := fun a _ _ => isEmptyElim a
  have hrange : Set.range g = ∅ := by
    rw [← Set.image_univ]
    exact Set.image_eq_empty.mpr (Set.eq_empty_of_isEmpty _)
  refine ⟨(Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap hcont hinj
    hopen).toIsEmbedding, ?_⟩
  rw [hrange]
  exact isClosed_empty

private theorem w448851 {X Y : Scheme.{u}} (f : X ⟶ Y) [IsEmpty ↥X] :
    SurjectiveOnStalks f := by
  constructor
  intro x
  exact isEmptyElim x

private theorem w630048 {X Y : Scheme.{u}} (f : X ⟶ Y) [IsEmpty ↥X] :
    IsPreimmersion f := by
  have := w448851 f
  constructor
  exact (w558352 ⇑f.base).toIsEmbedding

private theorem w049753 {X Y : Scheme.{u}} (f : X ⟶ Y) [IsEmpty ↥X] :
    IsClosedImmersion f := by
  have := w448851 f
  have := w630048 f
  constructor
  exact w558352 ⇑f.base

private theorem w813810 {X Y : Scheme.{u}} (f : X ⟶ Y) [IsEmpty ↥X] :
    IsSeparated f := by
  constructor
  exact w049753 (pullback.diagonal f)

private theorem w156648 {X Y : Scheme.{u}} (f : X ⟶ Y) [IsEmpty ↥X] :
    QuasiCompact f := by
  have hc : ∀ s : Set ↥X, IsCompact s := by
    intro s
    rw [Set.eq_empty_of_isEmpty s]
    exact isCompact_empty
  constructor
  intro _ _ _
  exact hc _

private theorem w874655 {X Y : Scheme.{u}} (f : X ⟶ Y) [IsEmpty ↥X] :
    UniversallyClosed f := by
  constructor
  intro X' _ i₁ _ f' _ s _
  have : IsEmpty ↥X' := Function.isEmpty ⇑i₁.base
  have h : ⇑f'.base '' s = ∅ := Set.image_eq_empty.mpr (Set.eq_empty_of_isEmpty s)
  rw [h]
  exact isClosed_empty

private theorem w437015 (R S : Type u) [CommRing R] [CommRing S]
    [Algebra R S] [Subsingleton S] : Algebra.FiniteType R S := by
  refine ⟨⟨∅, le_antisymm le_top (SetLike.le_def.mpr fun x _ => ?_)⟩⟩
  rw [show x = 0 from Subsingleton.elim x 0]
  exact zero_mem _

private theorem w901151 {R S : Type u} [CommRing R] [CommRing S]
    (hS : Subsingleton S) (φ : R →+* S) : RingHom.FiniteType φ :=
  @w437015 R S _ _ φ.toAlgebra hS

private theorem w115598 {X Y : Scheme.{u}} (f : X ⟶ Y) [IsEmpty ↥X] :
    LocallyOfFiniteType f := by
  constructor
  intro U _ V hV e
  exact w901151 (w196194 hV)
    (CommRingCat.Hom.hom (Scheme.Hom.appLE f U V e))

theorem w216248 {X Y : Scheme.{u}} (f : X ⟶ Y) [IsEmpty ↥X] : IsProper f := by
  have := w049753 f
  have := w156648 f
  have := w813810 f
  have := w874655 f
  have := w115598 f
  have := w230380 f
  constructor

theorem w431462 {X Y : Scheme.{u}}
    (f : (⊤ : X.IdealSheafData).subscheme ⟶ Y) : Smooth f := by
  have : IsEmpty ↥((⊤ : X.IdealSheafData).subscheme) := inferInstance
  exact w230380 f

theorem w266663 {X Y : Scheme.{u}}
    (f : (⊤ : X.IdealSheafData).subscheme ⟶ Y) : IsProper f := by
  have : IsEmpty ↥((⊤ : X.IdealSheafData).subscheme) := inferInstance
  exact w216248 f

theorem w451718 {A B Z : Scheme.{u}} (f : A ⨿ B ⟶ Z) :
    coprod.desc ((coprod.inl : A ⟶ A ⨿ B) ≫ f) ((coprod.inr : B ⟶ A ⨿ B) ≫ f) = f :=
  coprod.hom_ext (coprod.inl_desc _ _) (coprod.inr_desc _ _)

theorem w249051 {A B Z : Scheme.{u}} (f : A ⨿ B ⟶ Z)
    (h₁ : Smooth ((coprod.inl : A ⟶ A ⨿ B) ≫ f))
    (h₂ : Smooth ((coprod.inr : B ⟶ A ⨿ B) ≫ f)) : Smooth f := by
  have h := w310599 _ _ h₁ h₂
  rwa [w451718] at h

end w947660
