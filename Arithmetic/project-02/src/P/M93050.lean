import P.M58238

noncomputable section

namespace w439130.w285463.v861911



section
open CategoryTheory AlgebraicGeometry

theorem w637115 (R : CommRingCat.{0}) [IsLocalRing R] (g : Spec R ⟶ Spec R)
    (hg : g = 𝟙 _) :
    (Spec R).presheaf.germ ⊤ (g (IsLocalRing.closedPoint R)) trivial ≫
      Scheme.stalkClosedPointTo g = (Scheme.ΓSpecIso R).hom := by
  rw [← Spec.map_id] at hg
  subst hg
  rw [Scheme.germ_stalkClosedPointTo_Spec, Category.comp_id]

theorem w766838 (X : Scheme.{0}) [IsIntegral X] (y : X) (s : Γ(X, ⊤)) :
    algebraMap (X.presheaf.stalk y) X.functionField (X.presheaf.germ ⊤ y trivial s) =
      X.presheaf.germ ⊤ (genericPoint X) trivial s :=
  congrArg (fun φ => φ.hom s)
    (X.presheaf.germ_stalkSpecializes (U := ⊤) trivial ((genericPoint_spec X).specializes trivial))

theorem w971425 {F : Type} [Field F] (C : w285463 F) (x : C.v294081) (a : F) :
    v230335 x.1 (algebraMap F C.field a) a := by
  refine ⟨C.X.presheaf.germ ⊤ x.v903378 trivial (C.hom.appTop ((Scheme.ΓSpecIso (.of F)).inv a)),
    (w766838 C.X _ _).trans rfl, ?_⟩
  have h1 := congrArg (fun φ => φ.hom ((Scheme.ΓSpecIso (.of F)).inv a))
    (w637115 (.of F) (x.1 ≫ C.hom) x.2)
  have h3 := congrArg (fun φ => (φ ≫ Scheme.stalkClosedPointTo x.1).hom
    ((Scheme.ΓSpecIso (.of F)).inv a)) (C.hom.germ_stalkMap ⊤ x.v903378 trivial)
  simp only [Scheme.stalkClosedPointTo_comp] at h1 h3
  exact (h3.symm.trans h1).trans (by simp)

theorem w234964 {F : Type} [Field F] (C : w285463 F) :
    w470903 C.X ≫ C.hom = spec (algebraMap F C.field) := by
  rw [← cancel_mono (Spec.map (Scheme.ΓSpecIso (.of F)).hom), Category.assoc,
    SpecMap_ΓSpecIso_hom, Scheme.toSpecΓ_naturality C.hom, w470903,
    Scheme.fromSpecStalk_toSpecΓ_assoc, spec, ← SpecMap_ΓSpecIso_hom, ← Spec.map_comp,
    ← Spec.map_comp,
    show CommRingCat.ofHom (algebraMap F C.field) = (Scheme.ΓSpecIso (.of F)).inv ≫
      C.hom.appTop ≫ C.X.presheaf.germ ⊤ _ trivial from rfl, Iso.hom_inv_id_assoc]

end


theorem w263569 : w061599 := by
  intro _ hU hV F _ C
  have hc : ∀ a z, algebraMap F C.field a ∈ w461946 z := fun a z =>
    ((hU C.X).2.2 ⊤ trivial
      (C.hom.appTop ((AlgebraicGeometry.Scheme.ΓSpecIso (.of F)).inv a)) z trivial).1
  refine ⟨w234964 C, hc, fun x f a => ?_⟩
  obtain ⟨φ, hφ, w196696⟩ := (hV C.X F x.1).1
  have hca : φ ⟨_, hc a (v586620 x.1)⟩ = a := by
    obtain ⟨_, e⟩ := (hφ _ a).1 (w971425 C x a)
    exact e
  have w307406 : ∀ g, w593040 x.v903378 g ↔ ∃ h : g ∈ w461946 (v586620 x.1), φ ⟨g, h⟩ = 0 := by
    intro g
    constructor
    · rintro ⟨b, hb, rfl⟩
      have hg : algebraMap _ C.field b ∈ w461946 (v586620 x.1) := ⟨b, rfl⟩
      refine ⟨hg, not_not.1 fun w713276 => ?_⟩
      exact ((hU C.X).1 _ |>.2.2 _ hg).1 ((w196696 ⟨_, hg⟩).1 w713276) ⟨b, hb, rfl⟩
    · rintro ⟨hg, e⟩
      by_contra hn
      exact ((w196696 ⟨g, hg⟩).2 (((hU C.X).1 g).2.2 _ hg |>.2 hn)) e
  rw [hφ, w307406]
  constructor
  · rintro ⟨h, e⟩
    refine ⟨sub_mem h (hc a _), ?_⟩
    have : (⟨f - algebraMap F C.field a, sub_mem h (hc a _)⟩ : w461946 (v586620 x.1)) =
      ⟨f, h⟩ - ⟨_, hc a _⟩ := rfl
    rw [this, map_sub, e, hca, sub_self]
  · rintro ⟨h, e⟩
    have hf : f ∈ w461946 (v586620 x.1) := by simpa using add_mem h (hc a (v586620 x.1))
    refine ⟨hf, ?_⟩
    have : (⟨f - algebraMap F C.field a, h⟩ : w461946 (v586620 x.1)) =
      ⟨f, hf⟩ - ⟨_, hc a _⟩ := rfl
    rw [this, map_sub, hca, sub_eq_zero] at e
    exact e

end w439130.w285463.v861911
