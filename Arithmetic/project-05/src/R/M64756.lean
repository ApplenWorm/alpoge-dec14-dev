import Mathlib
import R.M25534
import R.M30114
import R.M84029
import R.M20924
import R.M21731
import R.M39239
import R.M86067
import R.M84508
import R.M40628
import R.M10761
import R.M28882
import R.M53969
import R.M60657
import R.M91866
import R.M11020
import R.M10459
import R.M91027
import R.M70229
import R.M14736
import R.M49707
import R.M24439
import R.M87560
import R.M37205
import R.M20838
import R.M85715
import R.M17238
import R.M25903
import R.M01475
import R.M78482
import R.M47355
import R.M19847
import R.M99152
import R.M75610
import R.M48738
import R.M36604
import R.M75363
import R.M69250
import R.M37177
import R.M20159
import R.M05136
import R.M31313
import R.M79618
import R.M27649

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace w947660

private theorem w071299 {X : Scheme.{u}} (U : X.Opens) :
    AlgebraicGeometry.Smooth U.ι := by
  rw [← AlgebraicGeometry.Scheme.Hom.smoothLocus_eq_top_iff]
  apply le_antisymm le_top
  intro x _
  have hg : (CommRingCat.Hom.hom
      (AlgebraicGeometry.Scheme.Hom.stalkMap U.ι x)).FormallySmooth :=
    RingHom.FormallySmooth.of_bijective (ConcreteCategory.bijective_of_isIso _)
  exact hg

private theorem w343092 {X Z : Scheme.{u}} (f : X ⟶ Z)
    [AlgebraicGeometry.LocallyOfFinitePresentation f] (U : X.Opens)
    (hU : U ≤ AlgebraicGeometry.Scheme.Hom.smoothLocus f) :
    AlgebraicGeometry.Smooth (U.ι ≫ f) := by
  rw [← AlgebraicGeometry.Scheme.Hom.smoothLocus_eq_top_iff]
  apply le_antisymm le_top
  intro x _
  have hx : (CommRingCat.Hom.hom
      (AlgebraicGeometry.Scheme.Hom.stalkMap f (U.ι x))).FormallySmooth := hU x.2
  have hg : (CommRingCat.Hom.hom
      (AlgebraicGeometry.Scheme.Hom.stalkMap U.ι x)).FormallySmooth :=
    RingHom.FormallySmooth.of_bijective (ConcreteCategory.bijective_of_isIso _)
  have heq : (CommRingCat.Hom.hom
        (AlgebraicGeometry.Scheme.Hom.stalkMap (U.ι ≫ f) x)).FormallySmooth =
      (CommRingCat.Hom.hom (AlgebraicGeometry.Scheme.Hom.stalkMap f (U.ι x) ≫
        AlgebraicGeometry.Scheme.Hom.stalkMap U.ι x)).FormallySmooth :=
    congrArg (fun φ => (CommRingCat.Hom.hom φ).FormallySmooth)
      (AlgebraicGeometry.Scheme.Hom.stalkMap_comp U.ι f x)
  exact Eq.mpr heq (RingHom.FormallySmooth.comp hx hg)

private theorem w525216 {X Z : Scheme.{u}} (f : X ⟶ Z)
    [AlgebraicGeometry.LocallyOfFinitePresentation f] (x : ↥X) :
    x ∈ (↑(w541461 f) : Set ↥X) ↔
      x ∉ (↑(AlgebraicGeometry.Scheme.Hom.smoothLocus f) : Set ↥X) :=
  Iff.rfl

private theorem w421029 {X W : Scheme.{u}} (f : X ⟶ W)
    [AlgebraicGeometry.IsClosedImmersion f] (V : W.Opens) :
    AlgebraicGeometry.Scheme.Hom.ker (f ∣_ V) =
      (AlgebraicGeometry.Scheme.Hom.ker f).comap V.ι :=
  w315883.w467390 f V.ι (f ∣_ V) ((f ⁻¹ᵁ V).ι)
    (AlgebraicGeometry.isPullback_morphismRestrict f V).flip

private theorem w153915 {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
    [AlgebraicGeometry.IsAffine Y] {w864074 : Y ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.LocallyOfFiniteType w864074] (S : w534533 k Y w864074)
    (h : S.w336351) : S.w124268 h = (S.w344573 h).w284677 := rfl

private noncomputable def w311982 {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
    [AlgebraicGeometry.IsAffine Y] {w864074 : Y ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.LocallyOfFiniteType w864074] (D : w716446 k Y w864074)
    (w800953 : w852030.{u}) (r : Γ(D.w210473, ⊤)) :
    w716446 k (D.emb ⁻¹ᵁ D.w210473.basicOpen r).toScheme
      ((D.emb ⁻¹ᵁ D.w210473.basicOpen r).ι ≫ w864074) where
  w210473 := (D.w210473.basicOpen r).toScheme
  w398194 := (D.w210473.basicOpen r).ι ≫ D.w398194
  emb := D.emb ∣_ D.w210473.basicOpen r
  w517248 := (AlgebraicGeometry.isAffineOpen_top D.w210473).basicOpen r
  w351380 := by
    have := D.w351380
    have := w071299 (D.w210473.basicOpen r)
    infer_instance
  w480141 := inferInstance
  w874195 := by
    have : AlgebraicGeometry.IsAffine (D.w210473.basicOpen r).toScheme :=
      (AlgebraicGeometry.isAffineOpen_top D.w210473).basicOpen r
    exact inferInstance
  w137800 := inferInstance
  w607529 := by
    rw [w421029]
    exact D.w607529.w664295 _
  comp_eq := by
    rw [← Category.assoc, AlgebraicGeometry.morphismRestrict_ι, Category.assoc, D.comp_eq]
  w113245 := by
    have := D.w351380
    have := w071299 (D.w210473.basicOpen r)
    exact w800953 k _ _ inferInstance

private theorem w128070
    (A : w940945.{u}) (hA : w969571 A) (hw : w676762 A)
    (k : Type u) [Field k] [CharZero k] (Y Y' : Scheme.{u})
    (p : Y ⟶ Spec (CommRingCat.of k)) (p' : Y' ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.LocallyOfFiniteType p] [AlgebraicGeometry.QuasiCompact p]
    [AlgebraicGeometry.IsReduced Y] [AlgebraicGeometry.IsAffine Y]
    [AlgebraicGeometry.LocallyOfFiniteType p'] [AlgebraicGeometry.QuasiCompact p']
    [AlgebraicGeometry.IsReduced Y'] [AlgebraicGeometry.IsAffine Y']
    (D : w716446 k Y p) (D' : w716446 k Y' p')
    (φ : D'.w210473 ⟶ D.w210473) (w435196 : AlgebraicGeometry.Smooth φ) (ψ : Y' ⟶ Y)
    (hφ : φ ≫ D.w398194 = D'.w398194)
    (hsq : IsPullback D'.emb ψ φ D.emb) :
    w543961 ψ (w315263 A hw k Y' p' D')
      (w315263 A hw k Y p D) := by
  have := w435196
  exact w882985 A hA hw k Y Y' p p' D D' φ ψ hφ hsq

private theorem w570888 {X : Scheme.{u}} (s : w129261 X) (Z : Set ↥X)
    (h : s.w284677.w602982 Z) : s.w602982 Z := by
  intro i hi x hx
  have w713276 : s.center i ≠ ⊤ := by
    intro h0
    have h1 : (s.center i).support = ⊥ :=
      (AlgebraicGeometry.Scheme.IdealSheafData.support_eq_bot_iff _).mpr h0
    have h2 : x ∈ ((⊥ : TopologicalSpace.Closeds ↥(s.v482225 i)) : Set ↥(s.v482225 i)) := by
      rw [← h1]; exact hx
    exact h2
  obtain ⟨j, hj, hji⟩ := s.w280504 hi w713276
  subst hji
  have h1 := h j (by rw [w129261.w141650]; exact hj) x
    (by rw [w129261.w513062]; exact hx)
  rwa [w129261.w473641] at h1

private theorem w891025 {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
    [AlgebraicGeometry.IsAffine Y] {w864074 : Y ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.LocallyOfFiniteType w864074] {S T : w534533 k Y w864074} (e : S = T)
    (hS : S.w336351) (hT : T.w336351) (Z : Set ↥Y)
    (h : (S.w344573 hS).w602982 Z) : (T.w344573 hT).w602982 Z := by
  subst e
  exact h

private theorem w704745 {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}}
    [AlgebraicGeometry.IsAffine Y] {w864074 : Y ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.LocallyOfFiniteType w864074] (D : w716446 k Y w864074) :
    AlgebraicGeometry.QuasiCompact w864074 := by
  rw [← D.comp_eq]
  infer_instance

theorem w900545
    (hres : w818840.{u}) (hB : (w605563 hres).w089194)
    (w062432 : w603051.{u})
    {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y]
    [AlgebraicGeometry.IsReduced Y] {w864074 : Y ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.LocallyOfFiniteType w864074] (D : w716446 k Y w864074)
    (w387345 : AlgebraicGeometry.Smooth w864074) (t : ℕ)
    (ht : t < (D.w386473 (w567758 hres w062432)).v725453) :
    (D.w386473 (w567758 hres w062432)).w531818 t = ⊤ := by
  have : AlgebraicGeometry.QuasiCompact w864074 := w704745 D
  have hiso := w315883.w713505 w315883.w266432 hres hB w062432
    (w315883.w926534 (w567758 hres w062432)) k Y w864074 D
  have hle : t ≤ (D.w386473 (w567758 hres w062432)).v725453 := le_of_lt ht
  have w482465 : NoetherianSpace
      ↥((D.w386473 (w567758 hres w062432)).w917469 t) :=
    w534533.w416817 _
      (w534533.w842751 (D.w386473 (w567758 hres w062432))) t hle
  have hopen : IsOpen ((D.w386473 (w567758 hres w062432)).w584232 t) :=
    hiso t ht
  apply (Scheme.IdealSheafData.w241542 _).mpr
  rw [Set.eq_empty_iff_forall_notMem]
  intro y hy
  have h1 := w534533.w400109
    (D.w386473 (w567758 hres w062432)) t hy
  have h2 : y ∈ (D.w386473 (w567758 hres w062432)).w584232 t :=
    w315883.w908144 hres hB w062432 D w387345 t ht y h1
  have h3 := w534533.w600204
    (D.w386473 (w567758 hres w062432)) t w482465 hopen hy
  rw [w534533.w591710, w534533.w175597] at h3
  exact h3 h2

theorem w519428
    (hres : w818840.{u}) (hB : (w605563 hres).w089194)
    (w062432 : w603051.{u})
    {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y]
    [AlgebraicGeometry.IsReduced Y] {w864074 : Y ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.LocallyOfFiniteType w864074] (D : w716446 k Y w864074)
    (w387345 : AlgebraicGeometry.Smooth w864074)
    (hbl : (D.w386473 (w567758 hres w062432)).w336351) (t : ℕ)
    (ht : t < (D.w386473 (w567758 hres w062432)).v725453) :
    ((D.w386473 (w567758 hres w062432)).w344573 hbl).center t = ⊤ := by
  rw [w534533.w298130, w534533.w580292,
    w900545 hres hB w062432 D w387345 t ht]
  exact AlgebraicGeometry.Scheme.ker_eq_top_of_isEmpty ..

private theorem w700446
    (hres : w818840.{u}) (hB : (w605563 hres).w089194)
    (w062432 : w603051.{u})
    {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y]
    [AlgebraicGeometry.IsReduced Y] {w864074 : Y ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.LocallyOfFiniteType w864074] (D : w716446 k Y w864074)
    (w387345 : AlgebraicGeometry.Smooth w864074)
    (hbl : (D.w386473 (w567758 hres w062432)).w336351) :
    ((D.w386473 (w567758 hres w062432)).w344573 hbl).w935166 = 0 := by
  by_contra w713276
  have h0 : 0 < ((D.w386473 (w567758 hres w062432)).w344573 hbl).w935166 :=
    Nat.pos_of_ne_zero w713276
  have h1 := w129261.w530093 _ h0
  have h2 := w129261.w060257 _ h0
  rw [w534533.w689804] at h1
  exact h2 (w519428 hres hB w062432 D w387345 hbl _ h1)

private theorem w929732
    (hres : w818840.{u}) (hB : (w605563 hres).w089194)
    (w062432 : w603051.{u})
    (hA : w969571 (w567758 hres w062432))
    (hw : w676762 (w567758 hres w062432))
    (w800953 : w852030.{u})
    {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y]
    [AlgebraicGeometry.IsReduced Y] {w864074 : Y ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.LocallyOfFiniteType w864074] [AlgebraicGeometry.QuasiCompact w864074]
    [AlgebraicGeometry.LocallyOfFinitePresentation w864074]
    (D : w716446 k Y w864074) :
    (w315263 (w567758 hres w062432) hw k Y w864074 D).w602982
      (↑(w541461 w864074) : Set ↥Y) := by
  intro i hi x hx
  by_contra hns
  have hy : (w315263 (w567758 hres w062432) hw k Y w864074 D).w011900 i x ∈
      (↑(AlgebraicGeometry.Scheme.Hom.smoothLocus w864074) : Set ↥Y) := by
    by_contra h
    exact hns ((w525216 w864074 _).mpr h)
  obtain ⟨W, w692410, hW⟩ :=
    ((AlgebraicGeometry.IsClosedImmersion.isClosedEmbedding D.emb).isInducing).isOpen_iff.mp
      (AlgebraicGeometry.Scheme.Hom.smoothLocus w864074).isOpen
  have w395006 :
      D.emb
        ((w315263 (w567758 hres w062432) hw k Y w864074 D).w011900 i x)
        ∈ W := by
    have h2 :
        (w315263 (w567758 hres w062432) hw k Y w864074 D).w011900 i x ∈
          ⇑D.emb ⁻¹' W := by
      rw [hW]; exact hy
    exact h2
  obtain ⟨U', w081415, w181987, w368280⟩ :=
    TopologicalSpace.Opens.isBasis_iff_nbhd.mp (AlgebraicGeometry.isBasis_basicOpen D.w210473)
      (show D.emb
          ((w315263 (w567758 hres w062432) hw k Y w864074 D).w011900 i x)
          ∈ (⟨W, w692410⟩ : D.w210473.Opens) from w395006)
  obtain ⟨r, hr⟩ := w081415
  have hyV : (w315263 (w567758 hres w062432) hw k Y w864074 D).w011900 i x ∈
      D.emb ⁻¹ᵁ D.w210473.basicOpen r := by
    have h3 :
        D.emb
          ((w315263 (w567758 hres w062432) hw k Y w864074 D).w011900 i x)
          ∈ D.w210473.basicOpen r := by
      rw [hr]; exact w181987
    exact h3
  have w525143 : (D.emb ⁻¹ᵁ D.w210473.basicOpen r) ≤
      AlgebraicGeometry.Scheme.Hom.smoothLocus w864074 := by
    intro z hz
    have h3 : D.emb z ∈ D.w210473.basicOpen r := hz
    rw [hr] at h3
    have h5 : z ∈ ⇑D.emb ⁻¹' W := w368280 h3
    rw [hW] at h5
    exact h5
  have w440107 : AlgebraicGeometry.IsAffine (D.emb ⁻¹ᵁ D.w210473.basicOpen r).toScheme :=
    ((AlgebraicGeometry.isAffineOpen_top D.w210473).basicOpen r).preimage D.emb
  have w953762 : AlgebraicGeometry.Smooth ((D.emb ⁻¹ᵁ D.w210473.basicOpen r).ι ≫ w864074) :=
    w343092 w864074 _ w525143
  have w259509 : AlgebraicGeometry.QuasiCompact ((D.emb ⁻¹ᵁ D.w210473.basicOpen r).ι ≫ w864074) :=
    inferInstance
  have hlen0 : (w315263 (w567758 hres w062432) hw k
      (D.emb ⁻¹ᵁ D.w210473.basicOpen r).toScheme
      ((D.emb ⁻¹ᵁ D.w210473.basicOpen r).ι ≫ w864074) (w311982 D w800953 r)).length = 0 := by
    rw [w780760, w153915, w129261.w141650]
    exact w700446 hres hB w062432 (w311982 D w800953 r) w953762 _
  have hps := w128070 (w567758 hres w062432) hA hw k Y
      (D.emb ⁻¹ᵁ D.w210473.basicOpen r).toScheme w864074
      ((D.emb ⁻¹ᵁ D.w210473.basicOpen r).ι ≫ w864074) D (w311982 D w800953 r)
      (D.w210473.basicOpen r).ι (w071299 (D.w210473.basicOpen r))
      (D.emb ⁻¹ᵁ D.w210473.basicOpen r).ι rfl
      (AlgebraicGeometry.isPullback_morphismRestrict D.emb (D.w210473.basicOpen r))
  obtain ⟨ρ, e, h1, h2, h3, h4, h5, w911673, h7⟩ := hps
  have w359046 :
      (w315263 (w567758 hres w062432) hw k Y w864074 D).w011900 i x ∈
        Set.range ⇑(D.emb ⁻¹ᵁ D.w210473.basicOpen r).ι := by
    rw [AlgebraicGeometry.Scheme.Opens.range_ι]
    exact hyV
  obtain ⟨x', w038371⟩ := w359046
  obtain ⟨z, w922698, hz2⟩ :=
    AlgebraicGeometry.Scheme.Pullback.exists_preimage_pullback
      (f := (D.emb ⁻¹ᵁ D.w210473.basicOpen r).ι)
      (g := (w315263 (w567758 hres w062432) hw k Y w864074 D).w011900 i)
      x' x w038371
  have hex : ∃ w, w ∈
      (((w315263 (w567758 hres w062432) hw k Y w864074 D).center i).comap
        (Limits.pullback.snd (D.emb ⁻¹ᵁ D.w210473.basicOpen r).ι
          ((w315263 (w567758 hres w062432) hw k Y w864074 D).w011900
            i))).support := by
    refine ⟨z, ?_⟩
    have hmem : z ∈
        (↑((((w315263 (w567758 hres w062432) hw k Y w864074 D).center
          i).comap (Limits.pullback.snd (D.emb ⁻¹ᵁ D.w210473.basicOpen r).ι
            ((w315263 (w567758 hres w062432) hw k Y w864074 D).w011900
              i))).support) : Set _) := by
      rw [w947660.v965450]
      show (Limits.pullback.snd (D.emb ⁻¹ᵁ D.w210473.basicOpen r).ι
          ((w315263 (w567758 hres w062432) hw k Y w864074 D).w011900 i)) z
          ∈ (↑((w315263 (w567758 hres w062432) hw k Y w864074 D).center
                i).support : Set _)
      rw [hz2]
      exact hx
    exact hmem
  obtain ⟨j, hj, -⟩ := (h4 i hi).mp hex
  rw [hlen0] at hj
  exact absurd hj (Nat.not_lt_zero j)

theorem w440170
    (hres : w818840.{u}) (hB : (w605563 hres).w089194)
    (w062432 : w603051.{u})
    (hA : w969571 (w567758 hres w062432))
    (hw : w676762 (w567758 hres w062432))
    (w800953 : w852030.{u})
    {k : Type u} [Field k] [CharZero k] {Y : Scheme.{u}} [AlgebraicGeometry.IsAffine Y]
    [AlgebraicGeometry.IsReduced Y] {w864074 : Y ⟶ Spec (CommRingCat.of k)}
    [AlgebraicGeometry.LocallyOfFiniteType w864074] [AlgebraicGeometry.QuasiCompact w864074]
    [AlgebraicGeometry.LocallyOfFinitePresentation w864074]
    (D : w716446 k Y w864074)
    (hbl : (D.w386473 (w567758 hres w062432)).w336351) :
    ((D.w386473 (w567758 hres w062432)).w344573 hbl).w602982
      (↑(w541461 w864074) : Set ↥Y) := by
  apply w570888
  have h := w929732 hres hB w062432 hA hw w800953 D
  rw [w780760] at h
  exact h

theorem w502064 :
    w111725.{u} w650186 w307225
      w481134 w648538 w799415 := by
  intro k _ _ Y w864074 _ _ _ _
  unfold w947660.w322038.w575010
  have w677949 :
      ((w697795 w307225 w481134 w648538
          k Y w864074).w386473 w650186).w336351 :=
    w783858 k Y w864074 _
  have key := w440170 w957296
    w643185 w307343
    (w827424 w957296 w643185
      w307343
      (w767882 (w605563 w957296) w643185))
    w783858 w409979
    (w697795 w307225 w481134 w648538
      k Y w864074) w677949
  rw [← w322038.w994161]
  exact w891025
    (w773537 w650186 w307225
      w481134 w648538 k Y w864074) w677949 _ _ key

end w947660
