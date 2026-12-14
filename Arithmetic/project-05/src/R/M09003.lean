import Mathlib
import R.M25534
import R.M61719
import R.M89968
import R.M88821
import R.M21731
import R.M16862
import R.M04576
import R.M55689
import R.M81407
import R.M84508
import R.M78985
import R.M20651
import R.M40628
import R.M64189
import R.M21671
import R.M52133
import R.M91027
import R.M20838
import R.M01475
import R.M20159
import R.M31313
import R.M27865
import R.M09138
import R.M65510
import R.M54978
import R.M22091
import R.M99161
import R.M95276
import R.M68874
import R.M57058
import R.M27649

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

noncomputable section

namespace w947660

def w806514 (B : w364034.{u}) : Prop :=
  ∀ (k : Type u) [Field k] [CharZero k] (Y V : Scheme.{u})
    (w864074 : Y ⟶ Spec (CommRingCat.of k)) (w119351 : V ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsAffine V]
    [AlgebraicGeometry.IsReduced Y] [AlgebraicGeometry.IsReduced V]
    [AlgebraicGeometry.LocallyOfFiniteType w864074] [AlgebraicGeometry.QuasiCompact w864074]
    [AlgebraicGeometry.LocallyOfFiniteType w119351] [AlgebraicGeometry.QuasiCompact w119351]
    (u : V ⟶ Y) (r : ℕ) [AlgebraicGeometry.SmoothOfRelativeDimension r u],
    u ≫ w864074 = w119351 → w543961 u (B k V w119351) (B k Y w864074)

theorem w353798 (A : w940945.{u})
    (hAlg : w969571 A) (hw : w676762 A)
    (w246726 : w975425.{u}) (w490711 : w544082.{u})
    (w387345 : w650846.{u}) (hex : w650310 A w246726 w490711 w387345)
    (hcmp : w429462.{u}) :
    w806514 (w085903 A w246726 w490711 w387345 hex) := by
  intro k _ _ Y V w864074 w119351 _ _ _ _ _ _ _ _ u r _ hu
  exact w269769 A hAlg hw w246726 w490711 w387345 hex hcmp
    k Y V w864074 w119351 u r hu

private theorem w028898 {A B C : Scheme.{u}} (f : A ⟶ B) (g : B ⟶ C)
    (r : ℕ) [AlgebraicGeometry.SmoothOfRelativeDimension r f]
    [AlgebraicGeometry.SmoothOfRelativeDimension 0 g] :
    AlgebraicGeometry.SmoothOfRelativeDimension r (f ≫ g) := by
  have h : AlgebraicGeometry.SmoothOfRelativeDimension (r + 0) (f ≫ g) := inferInstance
  simpa using h

private theorem w511426 {A B C : Scheme.{u}} (f : A ⟶ B) (g : B ⟶ C)
    (r : ℕ) [AlgebraicGeometry.SmoothOfRelativeDimension 0 f]
    [AlgebraicGeometry.SmoothOfRelativeDimension r g] :
    AlgebraicGeometry.SmoothOfRelativeDimension r (f ≫ g) := by
  have h : AlgebraicGeometry.SmoothOfRelativeDimension (0 + r) (f ≫ g) := inferInstance
  simpa using h

private theorem w583876 {X Y : Scheme.{u}} (f : X ⟶ Y) (Z : X.Opens) (U₀ : Y.Opens)
    (W : Z.toScheme.Opens) (e : W ≤ (Z.ι ≫ f) ⁻¹ᵁ U₀) : Z.ι ''ᵁ W ≤ f ⁻¹ᵁ U₀ := by
  rintro x ⟨w, hw, rfl⟩
  simpa using e hw

private theorem w430962 (r : ℕ) :
    MorphismProperty.RespectsIso
      (@AlgebraicGeometry.SmoothOfRelativeDimension r : MorphismProperty Scheme.{u}) := by
  have hL : MorphismProperty.RespectsLeft
      (@AlgebraicGeometry.SmoothOfRelativeDimension r : MorphismProperty Scheme.{u})
      (MorphismProperty.isomorphisms Scheme.{u}) := by
    constructor
    intro X Y Z i hi f hf
    have : CategoryTheory.IsIso i := hi
    have : AlgebraicGeometry.IsOpenImmersion i := inferInstance
    have : AlgebraicGeometry.SmoothOfRelativeDimension 0 i := inferInstance
    have := hf
    exact w511426 i f r
  have hR : MorphismProperty.RespectsRight
      (@AlgebraicGeometry.SmoothOfRelativeDimension r : MorphismProperty Scheme.{u})
      (MorphismProperty.isomorphisms Scheme.{u}) := by
    constructor
    intro X Y Z i hi f hf
    have : CategoryTheory.IsIso i := hi
    have : AlgebraicGeometry.IsOpenImmersion i := inferInstance
    have : AlgebraicGeometry.SmoothOfRelativeDimension 0 i := inferInstance
    have := hf
    exact w028898 f i r
  exact ⟨⟩

private theorem w775098 (r : ℕ) {X Y : Scheme.{u}} (f : X ⟶ Y)
    {ι : Type u} (U : ι → X.Opens) (hU : iSup U = ⊤)
    (H : ∀ i, AlgebraicGeometry.SmoothOfRelativeDimension r ((U i).ι ≫ f)) :
    AlgebraicGeometry.SmoothOfRelativeDimension r f := by
  refine ⟨fun x => ?_⟩
  have htop : x ∈ (⊤ : X.Opens) := trivial
  rw [← hU] at htop
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp htop
  obtain ⟨H'⟩ := H i
  obtain ⟨U₀, hU₀, W, hW, hxW, e, w387345⟩ := H' ⟨x, hi⟩
  have e' : (U i).ι ''ᵁ W ≤ f ⁻¹ᵁ U₀ := w583876 f (U i) U₀ W e
  have hle : W ≤ (U i).ι ⁻¹ᵁ ((U i).ι ''ᵁ W) := by
    intro w hw
    exact ⟨w, hw, rfl⟩
  refine ⟨U₀, hU₀, (U i).ι ''ᵁ W, hW.image_of_isOpenImmersion (U i).ι,
    ⟨⟨x, hi⟩, hxW, rfl⟩, e', ?_⟩
  have h1 := Scheme.Hom.appLE_comp_appLE (U i).ι f U₀ ((U i).ι ''ᵁ W) W e' hle
  have h2 := Scheme.Opens.ι_appLE (U i) ((U i).ι ''ᵁ W) W hle
  have h3 : X.presheaf.map (homOfLE (le_refl ((U i).ι ''ᵁ W))).op
      = 𝟙 (X.presheaf.obj (Opposite.op ((U i).ι ''ᵁ W))) := by
    simp
  have h23 := h2.trans h3
  have key : ((U i).ι ≫ f).appLE U₀ W e = f.appLE U₀ ((U i).ι ''ᵁ W) e' :=
    h1.symm.trans ((congrArg (fun m => f.appLE U₀ ((U i).ι ''ᵁ W) e' ≫ m) h23).trans
      (Category.comp_id _))
  exact Eq.mp (congrArg (fun m =>
    RingHom.IsStandardSmoothOfRelativeDimension r (CommRingCat.Hom.hom m)) key) w387345

private theorem w869622 (r : ℕ) :
    AlgebraicGeometry.IsZariskiLocalAtSource
      (@AlgebraicGeometry.SmoothOfRelativeDimension r : MorphismProperty Scheme.{u}) := by
  have := w430962 r
  refine AlgebraicGeometry.IsZariskiLocalAtSource.mk' ?_ ?_
  · intro X Y f U hf
    have := hf
    have : AlgebraicGeometry.SmoothOfRelativeDimension 0 U.ι := inferInstance
    exact w511426 U.ι f r
  · intro X Y f ι U hU H
    exact w775098 r f U hU H

theorem w162084 {X' X : Scheme.{u}} (φ : X' ⟶ X) (r : ℕ)
    [AlgebraicGeometry.SmoothOfRelativeDimension r φ] {ι κ : Type u}
    (U : ι → X.Opens) (V : κ → X'.Opens) (β : κ → ι)
    (hβ : ∀ a, V a ≤ φ ⁻¹ᵁ (U (β a))) :
    AlgebraicGeometry.SmoothOfRelativeDimension r (w769918 φ U V β hβ) := by
  have := w869622 r
  have h : ∀ a : κ, AlgebraicGeometry.SmoothOfRelativeDimension r
      (φ.resLE (U (β a)) (V a) (hβ a) ≫ Sigma.ι (fun i => (U i).toScheme) (β a)) := by
    intro a
    have : AlgebraicGeometry.SmoothOfRelativeDimension 0
        (Sigma.ι (fun i => (U i).toScheme) (β a)) := inferInstance
    exact w028898 _ _ r
  exact AlgebraicGeometry.IsZariskiLocalAtSource.sigmaDesc h

theorem w867619 {k : Type u} [Field k]
    {X X' : Scheme.{u}}
    (f : X ⟶ Spec (CommRingCat.of k)) (f' : X' ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.LocallyOfFiniteType f] [AlgebraicGeometry.QuasiCompact f]
    [AlgebraicGeometry.IsReduced X]
    [AlgebraicGeometry.LocallyOfFiniteType f'] [AlgebraicGeometry.QuasiCompact f']
    [AlgebraicGeometry.IsReduced X']
    (φ : X' ⟶ X) (r : ℕ) [AlgebraicGeometry.SmoothOfRelativeDimension r φ]
    (hφ : φ ≫ f = f') :
    ∃ (W : Scheme.{u}) (q : W ⟶ Spec (CommRingCat.of k)) (c : W ⟶ X)
      (W' : Scheme.{u}) (q' : W' ⟶ Spec (CommRingCat.of k)) (c' : W' ⟶ X') (ψ : W' ⟶ W),
      AlgebraicGeometry.IsAffine W ∧ AlgebraicGeometry.IsReduced W ∧
        AlgebraicGeometry.LocallyOfFiniteType q ∧ AlgebraicGeometry.QuasiCompact q ∧
        AlgebraicGeometry.Etale c ∧ AlgebraicGeometry.Surjective c ∧ c ≫ f = q ∧
      AlgebraicGeometry.IsAffine W' ∧ AlgebraicGeometry.IsReduced W' ∧
        AlgebraicGeometry.LocallyOfFiniteType q' ∧ AlgebraicGeometry.QuasiCompact q' ∧
        AlgebraicGeometry.Etale c' ∧ AlgebraicGeometry.Surjective c' ∧ c' ≫ f' = q' ∧
      AlgebraicGeometry.SmoothOfRelativeDimension r ψ ∧ ψ ≫ c = c' ≫ φ ∧ ψ ≫ q = q' := by
  have w562137 : CompactSpace ↥X := QuasiCompact.compactSpace_of_compactSpace f
  have w995956 : CompactSpace ↥X' := QuasiCompact.compactSpace_of_compactSpace f'
  obtain ⟨ι, hι, U, w581553, w292569⟩ := w015549 X
  have : Finite ι := hι
  obtain ⟨κ, hκ, V, β, w440107, hβ, w209202⟩ := w129033 φ U w292569
  have : Finite κ := hκ
  have w799750 : AlgebraicGeometry.IsAffine (w850701 X U) := w288151 X U w581553
  have w647743 : AlgebraicGeometry.IsAffine (w850701 X' V) := w288151 X' V w440107
  have w673740 : CompactSpace ↥(w850701 X U) := inferInstance
  have w713643 : CompactSpace ↥(w850701 X' V) := inferInstance
  exact ⟨w850701 X U, w533316 X U ≫ f, w533316 X U,
    w850701 X' V, w533316 X' V ≫ f', w533316 X' V,
    w769918 φ U V β hβ,
    w799750, inferInstance, inferInstance,
    w375541 (w533316 X U ≫ f), inferInstance,
    w763726 X U w292569, rfl,
    w647743, inferInstance, inferInstance,
    w375541 (w533316 X' V ≫ f'), inferInstance,
    w763726 X' V w209202, rfl,
    w162084 φ r U V β hβ,
    w006393 φ U V β hβ,
    (by rw [← Category.assoc, w006393, Category.assoc, hφ])⟩

theorem w209027 (B : w364034.{u})
    (hB : w806514 B) (R : w748736.{u})
    (hR : ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
      (p : Y ⟶ Spec (CommRingCat.of k))
      [AlgebraicGeometry.LocallyOfFiniteType p] [AlgebraicGeometry.QuasiCompact p]
      [AlgebraicGeometry.IsReduced Y], w193475 B k Y p (R k Y p)) :
    w953847 R := by
  intro k _ _ X X' f f' _ _ _ _ _ _ φ r _ hφ
  obtain ⟨W, q, c, W', q', c', ψ, w799750, w361170, w262622, w162790, w502437, w472912, w173639,
    w647743, w041951, w018578, w562492, w286767, w440954, w037955, w386167, w363611, w216979⟩ :=
    w867619 f f' φ r hφ
  have := w799750
  have := w361170
  have := w262622
  have := w162790
  have := w502437
  have := w472912
  have := w647743
  have := w041951
  have := w018578
  have := w562492
  have := w286767
  have := w440954
  have := w386167
  have w435196 : AlgebraicGeometry.Smooth φ :=
    AlgebraicGeometry.SmoothOfRelativeDimension.smooth r φ
  have w339255 : AlgebraicGeometry.Smooth ψ :=
    AlgebraicGeometry.SmoothOfRelativeDimension.smooth r ψ
  have w733076 : AlgebraicGeometry.Flat φ := inferInstance
  have w500613 : AlgebraicGeometry.Flat ψ := inferInstance
  have w614571 : AlgebraicGeometry.Flat c' := inferInstance
  have hcs : ∀ y : ↥X, ∃ w, c w = y := fun y => w472912.surj y
  have w953194 : ∀ y : ↥X', ∃ w, c' w = y := fun y => w440954.surj y
  have hA : w095652 c (B k W q) (R k X f) := hR k X f W q c w173639 hcs
  have hA' : w095652 c' (B k W' q') (R k X' f') := hR k X' f' W' q' c' w037955 w953194
  have hC : w543961 ψ (B k W' q') (B k W q) := hB k W W' q q' ψ r w216979
  have h1 : w095652 φ ((R k X f).w254409 φ) (R k X f) :=
    w804897 (R k X f) φ
  have h2 : w095652 c' (((R k X f).w254409 φ).w254409 c')
      ((R k X f).w254409 φ) :=
    w804897 ((R k X f).w254409 φ) c'
  have h3 : w095652 (c' ≫ φ) (((R k X f).w254409 φ).w254409 c')
      (R k X f) := h2.comp h1
  have h4 : w095652 ψ ((B k W q).w254409 ψ) (B k W q) :=
    w804897 (B k W q) ψ
  have h5 : w095652 (c' ≫ φ) ((B k W q).w254409 ψ) (R k X f) := by
    have w095809 : w095652 (ψ ≫ c) ((B k W q).w254409 ψ) (R k X f) := h4.comp hA
    rwa [w363611] at w095809
  have w911673 := h3.v633342 h5
  have h7 := w911673.w284677
  have w376869 : w543961 ψ ((B k W q).w254409 ψ).w284677 (B k W q) := h4.w460277
  have w004267 := hC.v831783 w376869
  have w754179 := w004267.trans h7.symm
  have w206190 := h2.w284677
  have h12 := hA'.v478784 w206190 w754179
  have h13 : w543961 φ ((R k X f).w254409 φ).w284677 (R k X f) :=
    h1.w460277
  exact h13.v230986 h12.symm

private theorem w375261 (B : w364034.{u})
    (hres : ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
      (p : Y ⟶ Spec (CommRingCat.of k))
      [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
      [AlgebraicGeometry.LocallyOfFiniteType p] [AlgebraicGeometry.QuasiCompact p],
      w001512 k Y p (B k Y p))
    (w468319 : w406678 B)
    (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u}) (p : Y ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
    [AlgebraicGeometry.LocallyOfFiniteType p] [AlgebraicGeometry.QuasiCompact p]
    (s : w129261 Y) (hc : w193475 B k Y p s) :
    w001512 k Y p s := by
  obtain ⟨W, q, g, w799750, w361170, w262622, w162790, w515234, hgsurj, hgq⟩ :=
    w656179 Y p
  have := w799750
  have := w361170
  have := w262622
  have := w162790
  have := w515234
  have := hgsurj
  have : AlgebraicGeometry.Flat g := inferInstance
  have hsurj : ∀ y : ↥Y, ∃ w, g w = y := fun y => hgsurj.surj y
  have h1 : w095652 g (B k W q) s := hc W q g hgq hsurj
  have h2 : w095652 g (B k W q) (B k Y p) := w468319 k Y W p q g hgq hsurj
  exact w001512.v230986 k Y p (h2.v478784 h1 (w129261.w151141 _)) (hres k Y p)

private theorem w477525 (B : w364034.{u})
    (hres : ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
      (p : Y ⟶ Spec (CommRingCat.of k))
      [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
      [AlgebraicGeometry.LocallyOfFiniteType p] [AlgebraicGeometry.QuasiCompact p],
      w001512 k Y p (B k Y p))
    (w468319 : w406678 B) (R : w748736.{u})
    (w709338 : ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
      (p : Y ⟶ Spec (CommRingCat.of k))
      [AlgebraicGeometry.LocallyOfFiniteType p] [AlgebraicGeometry.QuasiCompact p]
      [AlgebraicGeometry.IsReduced Y], w193475 B k Y p (R k Y p))
    (w079035 : w953847 R)
    (k : Type u) [Field k] [CharZero k] (X : Scheme.{u}) (f : X ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.LocallyOfFiniteType f] [AlgebraicGeometry.QuasiCompact f]
    [AlgebraicGeometry.IsReduced X] :
    w001512 k X f (R k X f) := by
  have w474085 : ∀ i : X.affineCover.I₀,
      AlgebraicGeometry.IsOpenImmersion (X.affineCover.f i) := fun _ => inferInstance
  have hA : ∀ i : X.affineCover.I₀,
      AlgebraicGeometry.IsAffine (X.affineCover.X i) := fun _ => inferInstance
  have w388331 : ∀ i : X.affineCover.I₀,
      AlgebraicGeometry.IsReduced (X.affineCover.X i) := by
    intro i
    have := w474085 i
    exact inferInstance
  have w840951 : ∀ i : X.affineCover.I₀,
      AlgebraicGeometry.LocallyOfFiniteType (X.affineCover.f i ≫ f) := by
    intro i
    have := w474085 i
    exact inferInstance
  have w611706 : ∀ i : X.affineCover.I₀,
      AlgebraicGeometry.QuasiCompact (X.affineCover.f i ≫ f) := by
    intro i
    have := hA i
    have : CompactSpace ↥(X.affineCover.X i) := inferInstance
    exact w375541 (X.affineCover.f i ≫ f)
  have w898539 : ∀ i : X.affineCover.I₀,
      AlgebraicGeometry.SmoothOfRelativeDimension 0 (X.affineCover.f i) := by
    intro i
    have := w474085 i
    exact inferInstance
  have d : w541013 k f (R k X f) := by
    refine
      { cover := X.affineCover
        seq := fun i =>
          haveI := w840951 i
          haveI := w611706 i
          haveI := w388331 i
          R k (X.affineCover.X i) (X.affineCover.f i ≫ f)
        isPullback := ?_
        finiteType := w840951
        w246929 := ?_ }
    · intro i
      have := w840951 i
      have := w611706 i
      have := w388331 i
      have := w898539 i
      exact w079035 k X (X.affineCover.X i) f (X.affineCover.f i ≫ f)
        (X.affineCover.f i) 0 rfl
    · intro i
      have := hA i
      have := w840951 i
      have := w611706 i
      have := w388331 i
      exact w375261 B hres w468319 k (X.affineCover.X i)
        (X.affineCover.f i ≫ f)
        (R k (X.affineCover.X i) (X.affineCover.f i ≫ f))
        (w709338 k (X.affineCover.X i) (X.affineCover.f i ≫ f))
  refine ⟨d.w950721, d.w293549, d.w799469, ?_,
    d.w619711, d.w480985⟩
  exact d.w510140

theorem w465898 (B : w364034.{u})
    (hres : ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
      (p : Y ⟶ Spec (CommRingCat.of k))
      [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
      [AlgebraicGeometry.LocallyOfFiniteType p] [AlgebraicGeometry.QuasiCompact p],
      w001512 k Y p (B k Y p))
    (w468319 : w406678 B) (hopen : w999828 B)
    (w291879 : w892122 B) (hsmooth : w806514 B) :
    w193201.{u} := by
  have w362383 : ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
      (p : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType p]
      [AlgebraicGeometry.QuasiCompact p] [AlgebraicGeometry.IsReduced Y]
      [AlgebraicGeometry.IsAffine Y] (i : ℕ),
      i < (B k Y p).length → (B k Y p).center i ≠ ⊤ := by
    intro k _ _ Y p _ _ _ _ i hi
    exact w364034.w263337 B hopen k Y p i hi
  have H := w755037 B w362383 w468319
  obtain ⟨R, w709338⟩ : ∃ R : w748736.{u},
      ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
        (p : Y ⟶ Spec (CommRingCat.of k)) [AlgebraicGeometry.LocallyOfFiniteType p]
        [AlgebraicGeometry.QuasiCompact p] [AlgebraicGeometry.IsReduced Y],
        w193475 B k Y p (R k Y p) :=
    ⟨fun k _ _ Y p _ _ _ => (H k Y p).choose,
      fun k _ _ Y p _ _ _ => (H k Y p).choose_spec.2⟩
  have w079035 : w953847 R :=
    w209027 B hsmooth R w709338
  refine ⟨R, ?_, w079035, w689722 B hopen w291879 R w709338⟩
  refine (w838726 R).mpr ?_
  intro k _ _ X f _ _ _
  exact w477525 B hres w468319 R w709338 w079035 k X f

theorem w866611 (A : w940945.{u})
    (w246726 : w975425.{u}) (w490711 : w544082.{u})
    (w387345 : w650846.{u}) (hAlg : w969571 A) (hw : w676762 A)
    (hex : w650310 A w246726 w490711 w387345) (hcmp : w429462.{u})
    (w718637 : ∀ (k : Type u) [Field k] [CharZero k] (Y : Scheme.{u})
      (p : Y ⟶ Spec (CommRingCat.of k))
      [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsReduced Y]
      [AlgebraicGeometry.LocallyOfFiniteType p] [AlgebraicGeometry.QuasiCompact p],
      w001512 k Y p (w085903 A w246726 w490711 w387345 hex k Y p)) :
    w193201.{u} :=
  w465898
    (w085903 A w246726 w490711 w387345 hex) w718637
    (w847217 A hAlg hw w246726 w490711 w387345 hex hcmp)
    (w584498 A hAlg hw w246726 w490711 w387345 hex hcmp)
    (w557970 A hAlg hw w246726 w490711 w387345 hex hcmp)
    (w353798 A hAlg hw w246726 w490711 w387345 hex hcmp)

end w947660

end
