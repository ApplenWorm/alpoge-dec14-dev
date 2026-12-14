import P.M05289
import P.M19316

noncomputable section

open CategoryTheory AlgebraicGeometry w439130.V.w052580

namespace w439130.w772194.v795747.w403019

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem w663211 (A : Subalgebra k K) (q : PrimeSpectrum A) :
    (Spec.map (CommRingCat.ofHom A.val.toRingHom)).base (w797221 K) ⤳ q := by
  refine (PrimeSpectrum.le_iff_specializes (R := A) _ q).mp ?_
  intro a ha
  have ha' : A.val.toRingHom a ∈ IsLocalRing.maximalIdeal K := ha
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, isUnit_iff_ne_zero, not_not] at ha'
  have : a = 0 := Subtype.ext ha'
  rw [this]
  exact q.asIdeal.zero_mem

theorem w708286 (A : Subalgebra k K) :
    w029298 (Spec.map (CommRingCat.ofHom A.val.toRingHom)) :=
  fun q => w663211 A q

theorem w694660 {X : Scheme.{0}} [IsIntegral X] {x y : X} (h : y ⤳ x) :
    Function.Injective (X.presheaf.stalkSpecializes h).hom := by
  rw [injective_iff_map_eq_zero]
  intro s hs
  obtain ⟨U, hxU, a, rfl⟩ := X.presheaf.exists_germ_eq s
  rw [← CommRingCat.comp_apply, TopCat.Presheaf.germ_stalkSpecializes] at hs
  have ha : a = 0 :=
    germ_injective_of_isIntegral X y (h.mem_open U.isOpen hxU) (by rw [hs, map_zero])
  rw [ha, map_zero]

theorem w743093 {X : Scheme.{0}} {η : Spec (CommRingCat.of K) ⟶ X}
    (hη : w029298 η) : closure {η.base (w797221 K)} = (Set.univ : Set X) :=
  Set.eq_univ_of_forall fun x => specializes_iff_mem_closure.mp (hη x)

theorem w665043 (y : K) :
    w490211 (algebraMap K (Localization.AtPrime (w797221 K).asIdeal) y) = y :=
  IsLocalization.lift_eq _ _

theorem w996316 (A : Subalgebra k K) (q : PrimeSpectrum A)
    (s : (Spec (CommRingCat.of A)).presheaf.stalk q) :
    w087923 A q ((Spec.stalkIso (CommRingCat.of A) q).hom s) =
      w430987 (Spec.map (CommRingCat.ofHom A.val.toRingHom)) (w708286 A) q s := by
  suffices H : w087923 A q = (w430987 (Spec.map (CommRingCat.ofHom A.val.toRingHom))
      (w708286 A) q).comp (Spec.stalkIso (CommRingCat.of A) q).inv.hom by
    rw [H, RingHom.comp_apply, ← CommRingCat.comp_apply, Iso.hom_inv_id, CommRingCat.id_apply]
  refine IsLocalization.ringHom_ext q.asIdeal.primeCompl (RingHom.ext fun a => ?_)
  rw [RingHom.comp_apply, w870026, RingHom.comp_apply, RingHom.comp_apply]
  set φ := CommRingCat.ofHom A.val.toRingHom
  set u := (Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom a
  have h1 : (Spec.stalkIso (CommRingCat.of A) q).inv.hom (algebraMap A _ a) =
      ((Spec (CommRingCat.of A)).presheaf.germ ⊤ q trivial).hom u :=
    congrArg (fun g => g.hom a) (Spec.algebraMap_stalkIso_inv (R := CommRingCat.of A) (x := q))
  have h2 : ((Spec (CommRingCat.of A)).presheaf.stalkSpecializes (w708286 A q)).hom
      (((Spec (CommRingCat.of A)).presheaf.germ ⊤ q trivial).hom u) =
      ((Spec (CommRingCat.of A)).presheaf.germ ⊤ ((Spec.map φ).base (w797221 K)) trivial).hom u :=
    congrArg (fun g => g.hom u)
      (TopCat.Presheaf.germ_stalkSpecializes (Spec (CommRingCat.of A)).presheaf (U := ⊤)
        (show q ∈ (⊤ : (Spec (CommRingCat.of A)).Opens) from trivial) (w708286 A q))
  have h3 := Scheme.localRingHom_comp_stalkIso_apply φ (w797221 K)
    (((Spec (CommRingCat.of A)).presheaf.germ ⊤ ((Spec.map φ).base (w797221 K)) trivial).hom u)
  have h4 : (Spec.stalkIso (CommRingCat.of A) (PrimeSpectrum.comap φ.hom (w797221 K))).hom
      (((Spec (CommRingCat.of A)).presheaf.germ ⊤ ((Spec.map φ).base (w797221 K)) trivial).hom u) =
      algebraMap A _ ((Scheme.ΓSpecIso (CommRingCat.of A)).hom.hom u) :=
    congrArg (fun g => g.hom u) (Spec.germ_stalkMapIso_hom (R := CommRingCat.of A)
      (x := PrimeSpectrum.comap φ.hom (w797221 K)))
  have h5 : (Scheme.ΓSpecIso (CommRingCat.of A)).hom.hom u = a :=
    congrArg (fun g => g.hom a) (Scheme.ΓSpecIso (CommRingCat.of A)).inv_hom_id
  change (a : K) = w490211 ((Spec.stalkIso (CommRingCat.of K) (w797221 K)).hom.hom
    (((Spec.map φ).stalkMap (w797221 K)).hom
      (((Spec (CommRingCat.of A)).presheaf.stalkSpecializes (w708286 A q)).hom
        ((Spec.stalkIso (CommRingCat.of A) q).inv.hom (algebraMap A _ a)))))
  erw [h1, h2, ← h3, Iso.inv_hom_id_apply, h4, h5, Localization.localRingHom_to_map]
  exact (w665043 _).symm

theorem w720698 {Y : v827334 k K} {X : Scheme.{0}} {f : X ⟶ Spec (CommRingCat.of k)}
    {η : Spec (CommRingCat.of K) ⟶ X} {ι : ∀ b, Spec (CommRingCat.of (Y.w667821 b)) ⟶ X}
    (hι : w634510 Y f η ι) : w029298 η := by
  obtain ⟨hb, hcov, -⟩ := hι
  intro x
  obtain ⟨b, q, rfl⟩ := hcov x
  rw [← (hb b).2.2, Scheme.Hom.comp_apply]
  exact (ι b).base.hom.map_specializes (w663211 (Y.w667821 b) q)

theorem w907893 {Y : v827334 k K} {X : Scheme.{0}}
    {f : X ⟶ Spec (CommRingCat.of k)} {η : Spec (CommRingCat.of K) ⟶ X}
    {ι : ∀ b, Spec (CommRingCat.of (Y.w667821 b)) ⟶ X} (hι : w634510 Y f η ι) : IsIntegral X := by
  have hgen := w720698 hι
  obtain ⟨-, -, w418967, -⟩ := w261947.w616224 (Y := Y) (f := f) ⟨ι, η, hι⟩
  have : IrreducibleSpace X := by
    rw [irreducibleSpace_def, Set.top_eq_univ, ← w743093 hgen]
    exact isIrreducible_singleton.closure
  exact isIntegral_of_irreducibleSpace_of_isReduced X

theorem w204863 {X : Scheme.{0}} [IsIntegral X] (η : Spec (CommRingCat.of K) ⟶ X)
    (hη : w029298 η) (x : X) : Function.Injective (w430987 η hη x) := by
  have w291879 : IsField (X.presheaf.stalk (η.base (w797221 K))) :=
    isField_stalk_of_closure_mem_irreducibleComponents X _ (by
      simp [w743093 hη, irreducibleComponents_eq_singleton])
  let _ := w291879.toField
  have h1 : Function.Injective
      (w490211.comp (η.stalkMap (w797221 K) ≫ (Spec.stalkIso _ _).hom).hom) :=
    RingHom.injective _
  exact h1.comp (w694660 (hη x))

theorem w474146 {X X' : Scheme.{0}} (π : X' ⟶ X) {η : Spec (CommRingCat.of K) ⟶ X}
    {η' : Spec (CommRingCat.of K) ⟶ X'} (hη : w029298 η) (w018422 : w029298 η') (h : η' ≫ π = η)
    (x' : X') (r : X.presheaf.stalk (π.base x')) :
    w430987 η' w018422 x' ((π.stalkMap x').hom r) = w430987 η hη (π.base x') r := by
  subst h
  have key : X.presheaf.stalkSpecializes (hη (π.base x')) ≫ (η' ≫ π).stalkMap (w797221 K) =
      π.stalkMap x' ≫ X'.presheaf.stalkSpecializes (w018422 x') ≫ η'.stalkMap (w797221 K) := by
    rw [Scheme.Hom.stalkMap_comp, ← Category.assoc]
    exact (congrArg (· ≫ η'.stalkMap (w797221 K))
      (Scheme.Hom.stalkSpecializes_stalkMap π _ _ (w018422 x'))).trans (Category.assoc _ _ _)
  change w490211 ((π.stalkMap x' ≫ X'.presheaf.stalkSpecializes (w018422 x') ≫
      η'.stalkMap (w797221 K) ≫ (Spec.stalkIso _ _).hom).hom r) =
    w490211 ((X.presheaf.stalkSpecializes (hη (π.base x')) ≫ (η' ≫ π).stalkMap (w797221 K) ≫
      (Spec.stalkIso _ _).hom).hom r)
  rw [← Category.assoc (X.presheaf.stalkSpecializes _), key]
  simp only [Category.assoc]

theorem w512186 {Y : v827334 k K} {X : Scheme.{0}} {f : X ⟶ Spec (CommRingCat.of k)}
    {η : Spec (CommRingCat.of K) ⟶ X} {ι : ∀ b, Spec (CommRingCat.of (Y.w667821 b)) ⟶ X}
    (hι : w634510 Y f η ι) (hη : w029298 η) (b : Fin (Y.M + 1)) (q : PrimeSpectrum (Y.w667821 b))
    (x : X) (hx : (ι b).base q = x) : ∃ e : X.presheaf.stalk x ≃+* Localization.AtPrime q.asIdeal,
      ∀ r, w087923 (Y.w667821 b) q (e r) = w430987 η hη x r := by
  subst hx
  obtain ⟨hb, -, -⟩ := hι
  have := (hb b).1
  have : IsIso ((ι b).stalkMap q) :=
    (fun y => (inferInstance : IsIso ((ι b).stalkMap y))) q
  refine ⟨(asIso ((ι b).stalkMap q) ≪≫
    Spec.stalkIso (CommRingCat.of (Y.w667821 b)) q).commRingCatIsoToRingEquiv, fun r => ?_⟩
  rw [← w474146 (ι b) hη (w708286 (Y.w667821 b)) (hb b).2.2 q r]
  exact w996316 (Y.w667821 b) q _

end w439130.w772194.v795747.w403019
