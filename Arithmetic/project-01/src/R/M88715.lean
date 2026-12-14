import Mathlib
import R.M92452
import R.M77542
import R.M08729
import R.M59985
import R.M97060
import R.M88821
import R.M25199
import R.M22456
import R.M43004
import R.M21731
import R.M86067
import R.M56705
import R.M91250
import R.M45957
import R.M50658
import R.M81111
import R.M16686
import R.M04974
import R.M21671
import R.M99152
import R.M31313

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace w947660

private theorem w093555 :
    IsZariskiLocalAtSource (@LocallyOfFiniteType.{u}) := by
  have w062830 : HasRingHomProperty (@LocallyOfFiniteType.{u}) RingHom.FiniteType := inferInstance
  exact @HasRingHomProperty.instIsZariskiLocalAtSource (@LocallyOfFiniteType.{u}) _ w062830

private theorem w392965 :
    IsZariskiLocalAtSource (@Flat.{u}) := by
  have w062830 : HasRingHomProperty (@Flat.{u}) RingHom.Flat := inferInstance
  exact @HasRingHomProperty.instIsZariskiLocalAtSource (@Flat.{u}) _ w062830

private theorem w318706 {ι : Type u} {X : ι → Scheme.{u}} {Z : Scheme.{u}}
    (f : ∀ i, X i ⟶ Z) (hf : ∀ i, LocallyOfFiniteType (f i)) :
    LocallyOfFiniteType (Limits.Sigma.desc f) := by
  have := w093555
  exact IsZariskiLocalAtSource.sigmaDesc hf

private theorem w193080 {ι : Type u} {X : ι → Scheme.{u}} {Z : Scheme.{u}}
    (f : ∀ i, X i ⟶ Z) (hf : ∀ i, Flat (f i)) : Flat (Limits.Sigma.desc f) := by
  have := w392965
  exact IsZariskiLocalAtSource.sigmaDesc hf

private theorem w221816 (w387345 : w650846.{u})
    (k : Type u) [Field k] [CharZero k]
    (w937731 : ∀ (A : Scheme.{u}) (q : A ⟶ Spec (CommRingCat.of k)),
      AlgebraicGeometry.Smooth q → w059955 q [])
    (Y V : Scheme.{u}) (w864074 : Y ⟶ Spec (CommRingCat.of k))
    (w119351 : V ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsAffine V]
    [AlgebraicGeometry.IsReduced Y] [AlgebraicGeometry.IsReduced V]
    [AlgebraicGeometry.LocallyOfFiniteType w864074] [AlgebraicGeometry.QuasiCompact w864074]
    [AlgebraicGeometry.LocallyOfFiniteType w119351] [AlgebraicGeometry.QuasiCompact w119351]
    (G : w716446 k Y w864074) (P : w537749 G)
    (H : w716446 k V w119351) (Q : w537749 H)
    (u : V ⟶ Y) (r : ℕ) (hu : u ≫ w864074 = w119351)
    (ι : Type u) [Fintype ι] [DecidableEq ι] (pt : ι → ↥V)
    (ch : ∀ i, w288593 P H u r (pt i))
    (N : ℕ) (hN : ∀ i, (ch i).threshold ≤ N)
    (hcov : (⨆ i, (ch i).w748910) = ⊤) :
    ∃ (V'' : Scheme.{u}) (w343725 : V'' ⟶ Spec (CommRingCat.of k)) (c : V'' ⟶ V),
      AlgebraicGeometry.IsAffine V'' ∧ AlgebraicGeometry.IsReduced V'' ∧
      AlgebraicGeometry.LocallyOfFiniteType w343725 ∧ AlgebraicGeometry.QuasiCompact w343725 ∧
      AlgebraicGeometry.Etale c ∧ AlgebraicGeometry.Surjective c ∧ c ≫ w119351 = w343725 ∧
      (∃ (G' : w716446 k V'' w343725) (f : G'.w210473 ⟶ G.w210473),
        Nonempty (w537749 G') ∧
        AlgebraicGeometry.Smooth f ∧ f ≫ G.w398194 = G'.w398194 ∧
        CategoryTheory.IsPullback G'.emb (c ≫ u) f G.emb) ∧
      (∃ (H' : w716446 k V'' w343725) (g : H'.w210473 ⟶ H.w210473),
        Nonempty (w537749 H') ∧
        AlgebraicGeometry.Smooth g ∧ g ≫ H.w398194 = H'.w398194 ∧
        CategoryTheory.IsPullback H'.emb c g H.emb) := by
  classical
  have w396558 : Subsingleton ↥(Spec (CommRingCat.of k)) := inferInstance
  have w621030 : ∀ i, IsAffine (((ch i).w748910).toScheme) := fun i =>
    (ch i).w319845
  have w727962 : ∀ i, IsAffine ((ch i).w210473) := fun i => (ch i).w517248
  have w908729 : ∀ i, IsAffine ((H.w210473.basicOpen ((ch i).func)).toScheme) := fun i =>
    (isAffineOpen_top H.w210473).basicOpen ((ch i).func)
  have w440107 : IsAffine (w850701 V fun i => (ch i).w748910) :=
    w288151 V _ fun i => (ch i).w319845
  have w815063 : CompactSpace ↥(w850701 V fun i => (ch i).w748910) := inferInstance
  obtain ⟨e, he⟩ : ∃ e : ι → k, Function.Injective e := by
    refine ⟨fun i => ((Fintype.equivFin ι i : ℕ) : k), fun a b hab => ?_⟩
    have h2 : (Fintype.equivFin ι a : ℕ) = (Fintype.equivFin ι b : ℕ) := Nat.cast_injective hab
    exact (Fintype.equivFin ι).injective (Fin.eq_of_val_eq h2)
  refine ⟨w850701 V (fun i => (ch i).w748910),
    (w533316 V fun i => (ch i).w748910) ≫ w119351,
    w533316 V (fun i => (ch i).w748910),
    w440107, inferInstance, inferInstance,
    w375541 .., inferInstance,
    w763726 V _ hcov, rfl, ?_, ?_⟩
  · have w310546 : IsPullback (Limits.Sigma.map fun i => (ch i).w729444)
        ((w533316 V fun i => (ch i).w748910) ≫ u)
        (Limits.Sigma.desc fun i => (ch i).w507278) G.emb := by
      have h0 : IsPullback (Limits.Sigma.map fun i => (ch i).w729444)
          (Limits.Sigma.desc fun i => ((ch i).w748910).ι ≫ u)
          (Limits.Sigma.desc fun i => (ch i).w507278) G.emb :=
        w187871 G.emb (fun i => (ch i).w210473)
          (fun i => ((ch i).w748910).toScheme) (fun i => (ch i).w729444)
          (fun i => ((ch i).w748910).ι ≫ u) (fun i => (ch i).w507278)
          (fun i => (ch i).isPullback)
      have w429068 : (Limits.Sigma.desc fun i => ((ch i).w748910).ι ≫ u)
          = (w533316 V fun i => (ch i).w748910) ≫ u := by
        refine Limits.Sigma.hom_ext _ _ fun i => ?_
        simp
      rwa [w429068] at h0
    have w446165 : Smooth (Limits.Sigma.desc fun i => (ch i).w507278) :=
      w025158 _ fun i => (ch i).w048020
    have w134582 : (Limits.Sigma.desc fun i => (ch i).w507278) ≫ G.w398194
        = Limits.Sigma.desc fun i => (ch i).w398194 := by
      refine Limits.Sigma.hom_ext _ _ fun i => ?_
      simp [(ch i).comp_eq]
    have w172766 :
        Smooth ((Limits.Sigma.desc fun i => (ch i).w507278) ≫ G.w398194) := by
      rw [w134582]
      exact w025158 _ fun i => (ch i).w351380
    have w658328 :
        LocallyOfFiniteType ((Limits.Sigma.desc fun i => (ch i).w507278) ≫ G.w398194) := by
      rw [w134582]
      exact w318706 _ fun i => (ch i).w480141
    have w151534 : IsAffine (∐ fun i => (ch i).w210473) := inferInstance
    have w759579 : CompactSpace ↥(∐ fun i => (ch i).w210473) := inferInstance
    have w172593 :
        QuasiCompact ((Limits.Sigma.desc fun i => (ch i).w507278) ≫ G.w398194) :=
      w375541 ..
    have w409339 : IsClosedImmersion (Limits.Sigma.map fun i => (ch i).w729444) :=
      MorphismProperty.of_isPullback (P := (@IsClosedImmersion : MorphismProperty Scheme.{u}))
        w310546.flip G.w137800
    have w425585 : QuasiCompact G.emb := inferInstance
    have w953497 : QuasiCompact (Limits.Sigma.map fun i => (ch i).w729444) :=
      w836150 w310546.flip
    have w423810 : Flat (Limits.Sigma.desc fun i => (ch i).w507278) :=
      w193080 _ fun i => inferInstance
    have w199367 : (Limits.Sigma.map fun i => (ch i).w729444).ker
        = G.emb.ker.comap (Limits.Sigma.desc fun i => (ch i).w507278) :=
      w900051 w310546.flip
    have w816084 : w378854 (Limits.Sigma.map fun i => (ch i).w729444).ker := by
      rw [w199367]
      exact w378854.w907255 G.w607529 _
    have w639262 : (Limits.Sigma.map fun i => (ch i).w729444) ≫
        ((Limits.Sigma.desc fun i => (ch i).w507278) ≫ G.w398194)
        = (w533316 V fun i => (ch i).w748910) ≫ w119351 := by
      rw [← Category.assoc, w310546.w, Category.assoc, G.comp_eq, Category.assoc, hu]
    refine ⟨w451611 (∐ fun i => (ch i).w210473)
        ((Limits.Sigma.desc fun i => (ch i).w507278) ≫ G.w398194)
        (Limits.Sigma.map fun i => (ch i).w729444) w816084 w639262 (w937731 _ _ w172766),
      Limits.Sigma.desc fun i => (ch i).w507278, ⟨?_⟩, w446165, rfl, w310546⟩
    have hpres : ∀ i, ∃ σ : (ch i).w210473 ⟶ w776099 k (ULift.{u, 0} (Fin (P.dim + N + 1))),
        IsClosedImmersion σ ∧
        σ ≫ w643991 k (ULift.{u, 0} (Fin (P.dim + N + 1))) = (ch i).w398194 ∧
        w368123 (w643991 k (ULift.{u, 0} (Fin (P.dim + N + 1)))) σ
          (P.w640955 + (N - r) + 1) := fun i => (ch i).presentation N (hN i)
    choose σ w381333 w547474 w241475 using hpres
    have w683105 : ∀ i, IsClosedImmersion (σ i) := w381333
    have w255809 :
        IsClosedImmersion (w877034 k (P.dim + N + 1) e (fun i => (ch i).w210473) σ) :=
      w419455 k (P.dim + N + 1) e he (fun i => (ch i).w210473) σ
    have w498859 :
        IsClosedImmersion (w742506 k (P.dim + N + 1) e (fun i => (ch i).w210473) σ) :=
      inferInstance
    refine ⟨P.w640955 + (N - r) + 1 + 1, P.dim + N + 1 + 1,
      w742506 k (P.dim + N + 1) e (fun i => (ch i).w210473) σ, by omega, by omega,
      w498859, ?_, ?_⟩
    · refine w297454 k (P.dim + N + 1) e (fun i => (ch i).w210473) σ _ ?_
      intro i
      show Limits.Sigma.ι (fun j => (ch j).w210473) i ≫
          ((Limits.Sigma.desc fun j => (ch j).w507278) ≫ G.w398194) =
          σ i ≫ w643991 k (ULift.{u, 0} (Fin (P.dim + N + 1)))
      simp [(ch i).comp_eq, w547474 i]
    · exact w269253 w387345 k (P.dim + N + 1)
        (P.w640955 + (N - r) + 1) e he (fun i => (ch i).w210473) σ w241475
  · have w467485 : IsPullback
        (Limits.Sigma.map fun i => (H.emb ∣_ H.w210473.basicOpen ((ch i).func)))
        (w533316 V fun i => (ch i).w748910)
        (w533316 H.w210473 fun i => H.w210473.basicOpen ((ch i).func)) H.emb :=
      w187871 H.emb
        (fun i => (H.w210473.basicOpen ((ch i).func)).toScheme)
        (fun i => ((ch i).w748910).toScheme)
        (fun i => H.emb ∣_ H.w210473.basicOpen ((ch i).func))
        (fun i => ((ch i).w748910).ι)
        (fun i => (H.w210473.basicOpen ((ch i).func)).ι)
        (fun i => (ch i).w248179)
    have w189854 : Smooth (w533316 H.w210473 fun i => H.w210473.basicOpen ((ch i).func)) :=
      w025158 _ fun i => inferInstance
    have w442338 : LocallyOfFiniteType
        (w533316 H.w210473 fun i => H.w210473.basicOpen ((ch i).func)) :=
      inferInstance
    have w963132 : Flat (w533316 H.w210473 fun i => H.w210473.basicOpen ((ch i).func)) :=
      w193080 _ fun i => inferInstance
    have w696958 : IsAffine (w850701 H.w210473 fun i => H.w210473.basicOpen ((ch i).func)) :=
      w288151 H.w210473 _ fun i =>
        (isAffineOpen_top H.w210473).basicOpen ((ch i).func)
    have w515332 :
        CompactSpace ↥(w850701 H.w210473 fun i => H.w210473.basicOpen ((ch i).func)) :=
      inferInstance
    have w197267 : Smooth
        ((w533316 H.w210473 fun i => H.w210473.basicOpen ((ch i).func)) ≫
          H.w398194) := inferInstance
    have w346487 : LocallyOfFiniteType
        ((w533316 H.w210473 fun i => H.w210473.basicOpen ((ch i).func)) ≫
          H.w398194) := inferInstance
    have w263197 : QuasiCompact
        ((w533316 H.w210473 fun i => H.w210473.basicOpen ((ch i).func)) ≫
          H.w398194) := w375541 ..
    have w953124 : IsClosedImmersion
        (Limits.Sigma.map fun i => (H.emb ∣_ H.w210473.basicOpen ((ch i).func))) :=
      MorphismProperty.of_isPullback (P := (@IsClosedImmersion : MorphismProperty Scheme.{u}))
        w467485.flip H.w137800
    have w079493 : QuasiCompact H.emb := inferInstance
    have w291890 : QuasiCompact
        (Limits.Sigma.map fun i => (H.emb ∣_ H.w210473.basicOpen ((ch i).func))) :=
      w836150 w467485.flip
    have w105124 :
        (Limits.Sigma.map fun i => (H.emb ∣_ H.w210473.basicOpen ((ch i).func))).ker
          = H.emb.ker.comap
            (w533316 H.w210473 fun i => H.w210473.basicOpen ((ch i).func)) :=
      w900051 w467485.flip
    have w787571 : w378854
        (Limits.Sigma.map fun i => (H.emb ∣_ H.w210473.basicOpen ((ch i).func))).ker := by
      rw [w105124]
      exact w378854.w907255 H.w607529 _
    have w426745 :
        (Limits.Sigma.map fun i => (H.emb ∣_ H.w210473.basicOpen ((ch i).func))) ≫
          ((w533316 H.w210473 fun i => H.w210473.basicOpen ((ch i).func)) ≫
            H.w398194)
          = (w533316 V fun i => (ch i).w748910) ≫ w119351 := by
      rw [← Category.assoc, w467485.w, Category.assoc, H.comp_eq]
    refine ⟨w451611
        (w850701 H.w210473 fun i => H.w210473.basicOpen ((ch i).func))
        ((w533316 H.w210473 fun i => H.w210473.basicOpen ((ch i).func)) ≫ H.w398194)
        (Limits.Sigma.map fun i => (H.emb ∣_ H.w210473.basicOpen ((ch i).func)))
        w787571 w426745 (w937731 _ _ w197267),
      w533316 H.w210473 (fun i => H.w210473.basicOpen ((ch i).func)), ⟨?_⟩, w189854, rfl,
      w467485⟩
    have w978017 : ∀ i, IsClosedImmersion
        (w833334 k Q.dim Q.toAffine ((ch i).func) ≫
          (w128138 (w374198.{u} Q.dim 1) (Spec (CommRingCat.of k))).hom) :=
      fun i => inferInstance
    have w684064 : ∀ i,
        (w833334 k Q.dim Q.toAffine ((ch i).func) ≫
          (w128138 (w374198.{u} Q.dim 1) (Spec (CommRingCat.of k))).hom) ≫
            w643991 k (ULift.{u, 0} (Fin (Q.dim + 1)))
          = (H.w210473.basicOpen ((ch i).func)).ι ≫ H.w398194 := by
      intro i
      rw [Category.assoc, w813007]
      exact w376639 k Q.dim Q.toAffine ((ch i).func) H.w398194
        Q.w672433
    have w260789 : ∀ i,
        w368123 (w643991 k (ULift.{u, 0} (Fin (Q.dim + 1))))
          (w833334 k Q.dim Q.toAffine ((ch i).func) ≫
            (w128138 (w374198.{u} Q.dim 1) (Spec (CommRingCat.of k))).hom)
          (Q.w640955 + 1) :=
      fun i => w448896 w387345 k Q.dim Q.w640955 Q.toAffine
        ((ch i).func) Q.w258245
    have w733821 : IsClosedImmersion
        (w877034 k (Q.dim + 1) e (fun i => (H.w210473.basicOpen ((ch i).func)).toScheme)
          (fun i => w833334 k Q.dim Q.toAffine ((ch i).func) ≫
            (w128138 (w374198.{u} Q.dim 1) (Spec (CommRingCat.of k))).hom)) :=
      w419455 k (Q.dim + 1) e he
        (fun i => (H.w210473.basicOpen ((ch i).func)).toScheme)
        (fun i => w833334 k Q.dim Q.toAffine ((ch i).func) ≫
          (w128138 (w374198.{u} Q.dim 1) (Spec (CommRingCat.of k))).hom)
    have w314941 : IsClosedImmersion
        (w742506 k (Q.dim + 1) e (fun i => (H.w210473.basicOpen ((ch i).func)).toScheme)
          (fun i => w833334 k Q.dim Q.toAffine ((ch i).func) ≫
            (w128138 (w374198.{u} Q.dim 1) (Spec (CommRingCat.of k))).hom)) :=
      inferInstance
    refine ⟨Q.w640955 + 1 + 1, Q.dim + 1 + 1,
      w742506 k (Q.dim + 1) e (fun i => (H.w210473.basicOpen ((ch i).func)).toScheme)
        (fun i => w833334 k Q.dim Q.toAffine ((ch i).func) ≫
          (w128138 (w374198.{u} Q.dim 1) (Spec (CommRingCat.of k))).hom),
      by omega, by omega, w314941, ?_, ?_⟩
    · refine w297454 k (Q.dim + 1) e
        (fun i => (H.w210473.basicOpen ((ch i).func)).toScheme)
        (fun i => w833334 k Q.dim Q.toAffine ((ch i).func) ≫
          (w128138 (w374198.{u} Q.dim 1) (Spec (CommRingCat.of k))).hom) _ ?_
      intro i
      show Limits.Sigma.ι (fun j => (H.w210473.basicOpen ((ch j).func)).toScheme) i ≫
          ((w533316 H.w210473 fun j => H.w210473.basicOpen ((ch j).func)) ≫
            H.w398194) =
          (w833334 k Q.dim Q.toAffine ((ch i).func) ≫
            (w128138 (w374198.{u} Q.dim 1) (Spec (CommRingCat.of k))).hom) ≫
            w643991 k (ULift.{u, 0} (Fin (Q.dim + 1)))
      rw [w684064 i]
      simp
    · exact w269253 w387345 k (Q.dim + 1) (Q.w640955 + 1) e he
        (fun i => (H.w210473.basicOpen ((ch i).func)).toScheme)
        (fun i => w833334 k Q.dim Q.toAffine ((ch i).func) ≫
          (w128138 (w374198.{u} Q.dim 1) (Spec (CommRingCat.of k))).hom)
        w260789

theorem w466792
    (hS : w467790.{u}) (w387345 : w650846.{u})
    (k : Type u) [Field k] [CharZero k]
    (w937731 : ∀ (A : Scheme.{u}) (q : A ⟶ Spec (CommRingCat.of k)),
      AlgebraicGeometry.Smooth q → w059955 q [])
    (Y V : Scheme.{u}) (w864074 : Y ⟶ Spec (CommRingCat.of k))
    (w119351 : V ⟶ Spec (CommRingCat.of k))
    [AlgebraicGeometry.IsAffine Y] [AlgebraicGeometry.IsAffine V]
    [AlgebraicGeometry.IsReduced Y] [AlgebraicGeometry.IsReduced V]
    [AlgebraicGeometry.LocallyOfFiniteType w864074] [AlgebraicGeometry.QuasiCompact w864074]
    [AlgebraicGeometry.LocallyOfFiniteType w119351] [AlgebraicGeometry.QuasiCompact w119351]
    (G : w716446 k Y w864074) (P : w537749 G)
    (H : w716446 k V w119351) (Q : w537749 H)
    (u : V ⟶ Y) (r : ℕ) [AlgebraicGeometry.SmoothOfRelativeDimension r u]
    (hu : u ≫ w864074 = w119351) :
    ∃ (V'' : Scheme.{u}) (w343725 : V'' ⟶ Spec (CommRingCat.of k)) (c : V'' ⟶ V),
      AlgebraicGeometry.IsAffine V'' ∧ AlgebraicGeometry.IsReduced V'' ∧
      AlgebraicGeometry.LocallyOfFiniteType w343725 ∧ AlgebraicGeometry.QuasiCompact w343725 ∧
      AlgebraicGeometry.Etale c ∧ AlgebraicGeometry.Surjective c ∧ c ≫ w119351 = w343725 ∧
      (∃ (G' : w716446 k V'' w343725) (f : G'.w210473 ⟶ G.w210473),
        Nonempty (w537749 G') ∧
        AlgebraicGeometry.Smooth f ∧ f ≫ G.w398194 = G'.w398194 ∧
        CategoryTheory.IsPullback G'.emb (c ≫ u) f G.emb) ∧
      (∃ (H' : w716446 k V'' w343725) (g : H'.w210473 ⟶ H.w210473),
        Nonempty (w537749 H') ∧
        AlgebraicGeometry.Smooth g ∧ g ≫ H.w398194 = H'.w398194 ∧
        CategoryTheory.IsPullback H'.emb c g H.emb) := by
  classical
  have w815063 : CompactSpace ↥V := inferInstance
  have hch : ∀ y : ↥V, Nonempty (w288593 P H u r y) := fun y =>
    w630386 hS w387345 k Y V w864074 w119351 G P H u r hu y
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover
    (fun y : ↥V => ((((hch y).some.w748910) : V.Opens) : Set ↥V))
    (fun y => ((hch y).some.w748910).isOpen)
    (by intro x _; exact Set.mem_iUnion.mpr ⟨x, (hch x).some.mem_domain⟩)
  have hfin : Fintype { y : ↥V // y ∈ t } := FinsetCoe.fintype t
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ i : { y : ↥V // y ∈ t }, ((hch i.1).some).threshold ≤ N :=
    ⟨Finset.univ.sup fun i : { y : ↥V // y ∈ t } => ((hch i.1).some).threshold,
      fun i => Finset.le_sup
        (f := fun i : { y : ↥V // y ∈ t } => ((hch i.1).some).threshold) (Finset.mem_univ i)⟩
  refine w221816 w387345 k w937731 Y V w864074 w119351 G P H Q u r hu
    { y : ↥V // y ∈ t } (fun i => i.1) (fun i => (hch i.1).some) N hN ?_
  refine TopologicalSpace.Opens.ext ?_
  rw [TopologicalSpace.Opens.coe_iSup, TopologicalSpace.Opens.coe_top]
  refine Set.eq_univ_of_univ_subset fun x _ => ?_
  obtain ⟨y, hy, hxy⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ x))
  exact Set.mem_iUnion.mpr ⟨⟨y, hy⟩, hxy⟩

end w947660

end
