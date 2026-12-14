import Mathlib
import R.M21671

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace w947660

universe u

private theorem w363186 {X : Scheme.{u}} {J : Type u} {V : J → Scheme.{u}}
    (m : (j : J) → V j ⟶ X) (hm : ∀ j, IsOpenImmersion (m j))
    (hV : ∀ j, AlgebraicGeometry.IsReduced (V j))
    (hcov : ∀ x : ↥X, ∃ (j : J) (y : ↥(V j)), (m j).base y = x) :
    AlgebraicGeometry.IsReduced X := by
  have : ∀ x : ↥X, _root_.IsReduced ↥(X.presheaf.stalk x) := by
    intro x
    obtain ⟨j, y, hy⟩ := hcov x
    have := hm j
    have := hV j
    subst hy
    exact isReduced_of_injective (CommRingCat.Hom.hom ((m j).stalkMap y))
      (asIso ((m j).stalkMap y)).commRingCatIsoToRingEquiv.injective
  exact isReduced_of_isReduced_stalk X

private theorem w493997 {J : Type u} (f : J → Scheme.{u}) (x : ↥(∐ f)) :
    ∃ (j : J) (y : ↥(f j)), (Sigma.ι f j).base y = x := by
  refine ⟨((sigmaMk f).symm x).1, ((sigmaMk f).symm x).2, ?_⟩
  rw [← sigmaMk_mk]
  simp

private theorem w497845 {k : Type u} [Field k] {V : Scheme.{u}}
    [CompactSpace ↥V] (f : V ⟶ Spec (CommRingCat.of k)) : QuasiCompact f := by
  have : Subsingleton ↥(Spec (CommRingCat.of k)) := inferInstance
  refine ⟨fun W hW hW' => ?_⟩
  rcases Set.eq_empty_or_nonempty W with rfl | ⟨z, hz⟩
  · simp
  · have w390048 : W = Set.univ := Set.eq_univ_of_forall fun w => by
      rw [Subsingleton.elim w z]; exact hz
    rw [w390048]
    simpa using isCompact_univ

private theorem w351238 {k : Type u} [Field k] {W' : Scheme.{u}}
    [IsAffine W'] (q : W' ⟶ Spec (CommRingCat.of k)) [LocallyOfFiniteType q]
    {Z : Scheme.{u}} (g : W' ⟶ Z) : QuasiCompact g := by
  have hft : RingHom.FiniteType (q.appTop).hom :=
    (HasRingHomProperty.iff_of_isAffine (P := @LocallyOfFiniteType)
      (Q := @RingHom.FiniteType) (f := q)).mp inferInstance
  let : Algebra ↥Γ(Spec (CommRingCat.of k), ⊤) ↥Γ(W', ⊤) := (q.appTop).hom.toAlgebra
  have : Algebra.FiniteType ↥Γ(Spec (CommRingCat.of k), ⊤) ↥Γ(W', ⊤) := hft
  have hk : IsNoetherianRing ↥(CommRingCat.of k) := inferInstanceAs (IsNoetherianRing k)
  have : IsNoetherianRing ↥Γ(Spec (CommRingCat.of k), ⊤) := by
    have e : ↥(CommRingCat.of k) ≃+* ↥Γ(Spec (CommRingCat.of k), ⊤) :=
      (Scheme.ΓSpecIso (CommRingCat.of k)).symm.commRingCatIsoToRingEquiv
    exact isNoetherianRing_of_surjective ↥(CommRingCat.of k) ↥Γ(Spec (CommRingCat.of k), ⊤)
      e.toRingHom e.surjective
  have : IsNoetherianRing ↥Γ(W', ⊤) :=
    Algebra.FiniteType.isNoetherianRing ↥Γ(Spec (CommRingCat.of k), ⊤) ↥Γ(W', ⊤)
  have : TopologicalSpace.NoetherianSpace ↥(Spec Γ(W', ⊤)) :=
    inferInstanceAs (TopologicalSpace.NoetherianSpace (PrimeSpectrum ↥Γ(W', ⊤)))
  have e : ↥W' ≃ₜ ↥(Spec Γ(W', ⊤)) :=
    TopCat.homeoOfIso (Scheme.forgetToTop.mapIso W'.isoSpec)
  refine ⟨fun w626960 hVo hVc => ?_⟩
  have he : IsCompact (e '' (⇑g ⁻¹' w626960)) := TopologicalSpace.NoetherianSpace.isCompact _
  rwa [Homeomorph.isCompact_image] at he

theorem w454128 (Y : Scheme.{u}) {ι : Type u} (U : ι → Y.Opens)
    (W' : Scheme.{u}) [IsReduced W'] (g' : W' ⟶ Y) :
    IsReduced (pullback g' (w533316 Y U)) := by
  refine w363186
    (fun i => pullback.fst (pullback.snd g' (w533316 Y U))
      (Sigma.ι (fun j => (U j).toScheme) i)) (fun i => inferInstance) ?_ ?_
  · intro i
    have w642795 : IsOpenImmersion
        (Sigma.ι (fun j => (U j).toScheme) i ≫ w533316 Y U) := by
      rw [w244518]
      infer_instance
    have : IsReduced
        (pullback g' (Sigma.ι (fun j => (U j).toScheme) i ≫ w533316 Y U)) :=
      isReduced_of_isOpenImmersion
        (pullback.fst g' (Sigma.ι (fun j => (U j).toScheme) i ≫ w533316 Y U))
    exact isReduced_of_isOpenImmersion
      (pullbackLeftPullbackSndIso g' (w533316 Y U)
        (Sigma.ι (fun j => (U j).toScheme) i)).hom
  · intro x
    obtain ⟨i, y, hy⟩ :=
      w493997 (fun j => (U j).toScheme)
        ((pullback.snd g' (w533316 Y U)).base x)
    obtain ⟨z, w922698, _⟩ :=
      Scheme.Pullback.exists_preimage_pullback
        (f := pullback.snd g' (w533316 Y U))
        (g := Sigma.ι (fun j => (U j).toScheme) i) x y hy.symm
    exact ⟨i, z, w922698⟩

theorem w375739 (Y : Scheme.{u}) {ι : Type u} [Finite ι]
    (U : ι → Y.Opens) (hU : ∀ i, IsAffineOpen (U i))
    (W' : Scheme.{u}) (g' : W' ⟶ Y) [QuasiCompact g'] :
    CompactSpace ↥(pullback g' (w533316 Y U)) := by
  have : IsAffine (w850701 Y U) := w288151 Y U hU
  have : CompactSpace ↥(w850701 Y U) := inferInstance
  have : QuasiCompact (pullback.snd g' (w533316 Y U)) := inferInstance
  constructor
  have hcp := QuasiCompact.isCompact_preimage (f := pullback.snd g' (w533316 Y U))
    Set.univ isOpen_univ isCompact_univ
  simpa using hcp

theorem w617561 {k : Type u} [Field k]
    (Y : Scheme.{u}) (p : Y ⟶ Spec (CommRingCat.of k))
    [LocallyOfFiniteType p] [QuasiCompact p]
    {ι : Type u} [Finite ι] (U : ι → Y.Opens) (hU : ∀ i, IsAffineOpen (U i))
    (W' : Scheme.{u}) [IsAffine W'] [IsReduced W'] (q : W' ⟶ Spec (CommRingCat.of k))
    [LocallyOfFiniteType q] [QuasiCompact q] (g' : W' ⟶ Y) [Etale g'] (_hg : g' ≫ p = q) :
    ∃ (V : Scheme.{u}) (s : V ⟶ Spec (CommRingCat.of k))
      (r : V ⟶ pullback g' (w533316 Y U)),
      IsAffine V ∧ IsReduced V ∧ LocallyOfFiniteType s ∧ QuasiCompact s ∧
        Etale r ∧ Surjective r ∧
        r ≫ pullback.fst g' (w533316 Y U) ≫ q = s := by
  have : QuasiCompact g' := w351238 q g'
  have : IsReduced (pullback g' (w533316 Y U)) :=
    w454128 Y U W' g'
  have : CompactSpace ↥(pullback g' (w533316 Y U)) :=
    w375739 Y U hU W' g'
  have : LocallyOfFiniteType (pullback.fst g' (w533316 Y U)) := inferInstance
  have : LocallyOfFiniteType (pullback.fst g' (w533316 Y U) ≫ q) := inferInstance
  have : QuasiCompact (pullback.fst g' (w533316 Y U) ≫ q) :=
    w497845 _
  obtain ⟨V, s, r, h1, h2, h3, h4, h5, w911673, h7⟩ :=
    w656179 (pullback g' (w533316 Y U))
      (pullback.fst g' (w533316 Y U) ≫ q)
  exact ⟨V, s, r, h1, h2, h3, h4, h5, w911673, h7⟩

theorem w033489 (Y : Scheme.{u}) {ι : Type u} (U : ι → Y.Opens)
    (W' : Scheme.{u}) (g' : W' ⟶ Y) (V : Scheme.{u})
    (r : V ⟶ pullback g' (w533316 Y U)) [Etale r] :
    Etale (r ≫ pullback.fst g' (w533316 Y U)) := by
  have : Etale (pullback.fst g' (w533316 Y U)) := inferInstance
  infer_instance

theorem w739887 (Y : Scheme.{u}) {ι : Type u} (U : ι → Y.Opens)
    (W' : Scheme.{u}) (g' : W' ⟶ Y) [Etale g'] (V : Scheme.{u})
    (r : V ⟶ pullback g' (w533316 Y U)) [Etale r] :
    Etale (r ≫ pullback.snd g' (w533316 Y U)) := by
  have : Etale (pullback.snd g' (w533316 Y U)) := inferInstance
  infer_instance

theorem w593917 (Y : Scheme.{u}) {ι : Type u}
    (U : ι → Y.Opens) (hU : iSup U = ⊤)
    (W' : Scheme.{u}) (g' : W' ⟶ Y) (V : Scheme.{u})
    (r : V ⟶ pullback g' (w533316 Y U)) [Surjective r] :
    Surjective (r ≫ pullback.fst g' (w533316 Y U)) := by
  have := w763726 Y U hU
  have : Surjective (pullback.fst g' (w533316 Y U)) := inferInstance
  infer_instance

theorem w324232 (Y : Scheme.{u}) {ι : Type u}
    (U : ι → Y.Opens)
    (W' : Scheme.{u}) (g' : W' ⟶ Y) [Surjective g'] (V : Scheme.{u})
    (r : V ⟶ pullback g' (w533316 Y U)) [Surjective r] :
    Surjective (r ≫ pullback.snd g' (w533316 Y U)) := by
  have : Surjective (pullback.snd g' (w533316 Y U)) := inferInstance
  infer_instance

theorem w173317 (Y : Scheme.{u}) {ι : Type u}
    (U : ι → Y.Opens) (W' : Scheme.{u}) (g' : W' ⟶ Y) (V : Scheme.{u})
    (r : V ⟶ pullback g' (w533316 Y U)) :
    r ≫ pullback.fst g' (w533316 Y U) ≫ g' =
      r ≫ pullback.snd g' (w533316 Y U) ≫ w533316 Y U := by
  rw [pullback.condition]

end w947660
