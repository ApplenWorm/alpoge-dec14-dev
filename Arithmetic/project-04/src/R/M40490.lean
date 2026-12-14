import Mathlib
import R.M21671
import R.M27649

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace w947660

noncomputable section

variable {k : Type u} [Field k] {X W : Scheme.{u}}

private theorem w325044 (f : X ⟶ Spec (CommRingCat.of k)) (c : W ⟶ X)
    (K : Type u) [Field K] [Algebra k K] :
    (w485544 (c ≫ f) K ≫ c) ≫ f = w802283 (c ≫ f) K ≫ w130682 k K := by
  rw [Category.assoc]
  exact pullback.condition

def w515020 (f : X ⟶ Spec (CommRingCat.of k)) (c : W ⟶ X)
    (K : Type u) [Field K] [Algebra k K] :
    v288993 (c ≫ f) K ⟶ v288993 f K :=
  pullback.lift (w485544 (c ≫ f) K ≫ c) (w802283 (c ≫ f) K)
    (w325044 f c K)

@[simp]
theorem w206596 (f : X ⟶ Spec (CommRingCat.of k)) (c : W ⟶ X)
    (K : Type u) [Field K] [Algebra k K] :
    w515020 f c K ≫ w485544 f K = w485544 (c ≫ f) K ≫ c :=
  pullback.lift_fst _ _ _

@[simp]
theorem w627457 (f : X ⟶ Spec (CommRingCat.of k)) (c : W ⟶ X)
    (K : Type u) [Field K] [Algebra k K] :
    w515020 f c K ≫ w802283 f K = w802283 (c ≫ f) K :=
  pullback.lift_snd _ _ _

private theorem w393145 {P : MorphismProperty Scheme.{u}}
    [P.IsStableUnderBaseChange] {A B C' D : Scheme.{u}} {h : A ⟶ B} {v : A ⟶ C'} {v' : B ⟶ D}
    {b : C' ⟶ D} (sq : IsPullback h v v' b) (hb : P b) : P h :=
  MorphismProperty.IsStableUnderBaseChange.of_isPullback sq.flip hb

private theorem w538479 (f : X ⟶ Spec (CommRingCat.of k)) (c : W ⟶ X)
    (K : Type u) [Field K] [Algebra k K] :
    IsPullback (w515020 f c K) (w485544 (c ≫ f) K) (w485544 f K) c := by
  have h1 : IsPullback (w802283 (c ≫ f) K) (w485544 (c ≫ f) K)
      (w130682 k K) (c ≫ f) := (IsPullback.of_hasPullback (c ≫ f) (w130682 k K)).flip
  have h2 : IsPullback (w802283 f K) (w485544 f K) (w130682 k K) f :=
    (IsPullback.of_hasPullback f (w130682 k K)).flip
  refine IsPullback.of_right ?_ (w206596 f c K) h2
  rw [w627457]
  exact h1

theorem w391165 (f : X ⟶ Spec (CommRingCat.of k)) (c : W ⟶ X) [Etale c]
    (K : Type u) [Field K] [Algebra k K] : Etale (w515020 f c K) :=
  w393145 (P := @Etale) (w538479 f c K) ‹Etale c›

instance w834463 (f : X ⟶ Spec (CommRingCat.of k)) (c : W ⟶ X) [Etale c]
    (K : Type u) [Field K] [Algebra k K] : Etale (w515020 f c K) :=
  w391165 f c K

theorem w162938 (f : X ⟶ Spec (CommRingCat.of k)) (c : W ⟶ X) [Surjective c]
    (K : Type u) [Field K] [Algebra k K] : Surjective (w515020 f c K) :=
  w393145 (P := @Surjective) (w538479 f c K) ‹Surjective c›

instance w078372 (f : X ⟶ Spec (CommRingCat.of k)) (c : W ⟶ X) [Surjective c]
    (K : Type u) [Field K] [Algebra k K] : Surjective (w515020 f c K) :=
  w162938 f c K

theorem w035985 (p : W ⟶ Spec (CommRingCat.of k)) [IsAffine W]
    (K : Type u) [Field K] [Algebra k K] : IsAffine (v288993 p K) := by
  have : IsAffineHom (w485544 p K) :=
    w393145 (P := @IsAffineHom) (IsPullback.of_hasPullback p (w130682 k K))
      inferInstance
  exact isAffine_of_isAffineHom (f := w485544 p K)

theorem w100773 (f : X ⟶ Spec (CommRingCat.of k)) (c : W ⟶ X) [IsAffine W]
    (K : Type u) [Field K] [Algebra k K] : IsAffine (v288993 (c ≫ f) K) :=
  w035985 (c ≫ f) K

private theorem w396807 (Y : Scheme.{u})
    (h : ∀ y : ↥Y, _root_.IsReduced (Y.presheaf.stalk y)) : IsReduced Y := by
  have : ∀ y : ↥Y, _root_.IsReduced (Y.presheaf.stalk y) := h
  exact isReduced_of_isReduced_stalk Y

private theorem w361290 {A B : Scheme.{u}} (w : A ⟶ B)
    [IsOpenImmersion w] [IsReduced B] (a : ↥A) : _root_.IsReduced (A.presheaf.stalk a) :=
  isReduced_of_injective (CategoryTheory.inv (w.stalkMap a)).hom
    (ConcreteCategory.bijective_of_isIso (CategoryTheory.inv (w.stalkMap a))).1

private theorem w970034 {Y : Scheme.{u}} {ι : Type u} {Z : ι → Scheme.{u}}
    (j : ∀ i, Z i ⟶ Y) (hj : ∀ i, IsOpenImmersion (j i))
    (w512847 : ∀ (i : ι) (z : ↥(Z i)), _root_.IsReduced ((Z i).presheaf.stalk z))
    (hcov : ∀ y : ↥Y, ∃ (i : ι) (z : ↥(Z i)), (j i).base z = y) : IsReduced Y := by
  refine w396807 Y ?_
  intro y
  obtain ⟨i, z, rfl⟩ := hcov y
  have := hj i
  have := w512847 i z
  exact isReduced_of_injective ((j i).stalkMap z).hom
    (ConcreteCategory.bijective_of_isIso ((j i).stalkMap z)).1

private theorem w282506 {ι : Type u} (Z : ι → Scheme.{u}) (x : ↥(∐ Z)) :
    ∃ (i : ι) (y : ↥(Z i)), (Sigma.ι Z i).base y = x := by
  obtain ⟨y, hy⟩ := (sigmaOpenCover Z).covers x
  exact ⟨_, y, hy⟩

private theorem w303395 {A B C' : Scheme.{u}} (g1 : A ⟶ C') (g2 : B ⟶ C')
    (a : ↥A) (b : ↥B) (h : g1.base a = g2.base b) :
    ∃ z : ↥(pullback g1 g2), (pullback.snd g1 g2).base z = b := by
  obtain ⟨z, _, hz2⟩ := Scheme.Pullback.exists_preimage_pullback (f := g1) (g := g2) a b h
  exact ⟨z, hz2⟩

theorem w131787 (f : X ⟶ Spec (CommRingCat.of k))
    (K : Type u) [Field K] [Algebra k K] [IsReduced (v288993 f K)]
    {ι : Type u} (U : ι → X.Opens) :
    IsReduced (v288993 (w533316 X U ≫ f) K) := by
  have hsq : ∀ i : ι, IsPullback
      (pullback.snd (Sigma.ι (fun i => (U i).toScheme) i)
          (w485544 (w533316 X U ≫ f) K) ≫
        w515020 f (w533316 X U) K)
      (pullback.fst (Sigma.ι (fun i => (U i).toScheme) i)
        (w485544 (w533316 X U ≫ f) K))
      (w485544 f K) ((U i).ι) := by
    intro i
    have h := IsPullback.paste_horiz
      (IsPullback.of_hasPullback (Sigma.ι (fun i => (U i).toScheme) i)
        (w485544 (w533316 X U ≫ f) K)).flip
      (w538479 f (w533316 X U) K)
    rwa [w244518 X U i] at h
  refine w970034
    (Z := fun i => pullback (Sigma.ι (fun i => (U i).toScheme) i)
      (w485544 (w533316 X U ≫ f) K))
    (fun i => pullback.snd (Sigma.ι (fun i => (U i).toScheme) i)
      (w485544 (w533316 X U ≫ f) K))
    (fun i => inferInstance) (fun i z => ?_) ?_
  · have : IsOpenImmersion (pullback.snd (Sigma.ι (fun i => (U i).toScheme) i)
        (w485544 (w533316 X U ≫ f) K) ≫
        w515020 f (w533316 X U) K) :=
      w393145 (P := @IsOpenImmersion) (hsq i) inferInstance
    exact w361290
      (pullback.snd (Sigma.ι (fun i => (U i).toScheme) i)
        (w485544 (w533316 X U ≫ f) K) ≫
        w515020 f (w533316 X U) K) z
  · intro p
    obtain ⟨i, y, hy⟩ := w282506 (fun i => (U i).toScheme)
      ((w485544 (w533316 X U ≫ f) K).base p)
    obtain ⟨z, hz⟩ := w303395 (Sigma.ι (fun i => (U i).toScheme) i)
      (w485544 (w533316 X U ≫ f) K) y p hy
    exact ⟨i, z, hz⟩

theorem w426380 (X : Scheme.{u}) (f : X ⟶ Spec (CommRingCat.of k))
    [LocallyOfFiniteType f] [QuasiCompact f] [IsReduced X]
    (K : Type u) [Field K] [Algebra k K] [IsReduced (v288993 f K)] :
    ∃ (W : Scheme.{u}) (c : W ⟶ X) (g : v288993 (c ≫ f) K ⟶ v288993 f K),
      IsAffine W ∧ IsReduced W ∧ LocallyOfFiniteType (c ≫ f) ∧ QuasiCompact (c ≫ f) ∧
        Etale c ∧ Surjective c ∧
        IsAffine (v288993 (c ≫ f) K) ∧ IsReduced (v288993 (c ≫ f) K) ∧
        LocallyOfFiniteType (w802283 (c ≫ f) K) ∧
        QuasiCompact (w802283 (c ≫ f) K) ∧
        Etale g ∧ Surjective g ∧
        g ≫ w802283 f K = w802283 (c ≫ f) K ∧
        g ≫ w485544 f K = w485544 (c ≫ f) K ≫ c := by
  have : CompactSpace ↥X := QuasiCompact.compactSpace_of_compactSpace (f := f)
  obtain ⟨ι, hι, U, w581553, w292569⟩ := w015549 X
  have := hι
  have w799750 : IsAffine (w850701 X U) := w288151 X U w581553
  have hsurj : Surjective (w533316 X U) := w763726 X U w292569
  have hqc : QuasiCompact (w533316 X U ≫ f) := inferInstance
  have w385453 : IsAffine (v288993 (w533316 X U ≫ f) K) :=
    w100773 f (w533316 X U) K
  refine ⟨w850701 X U, w533316 X U, w515020 f (w533316 X U) K,
    w799750, inferInstance, inferInstance, hqc, inferInstance, hsurj, w385453,
    w131787 f K U, ?_, ?_, inferInstance, inferInstance,
    w627457 f (w533316 X U) K,
    w206596 f (w533316 X U) K⟩
  · exact w393145 (P := @LocallyOfFiniteType)
      (IsPullback.of_hasPullback (w533316 X U ≫ f) (w130682 k K)).flip inferInstance
  · exact w393145 (P := @QuasiCompact)
      (IsPullback.of_hasPullback (w533316 X U ≫ f) (w130682 k K)).flip inferInstance

end

end w947660
