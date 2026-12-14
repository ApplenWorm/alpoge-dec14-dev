import P.M11475

noncomputable section

namespace w439130.w611278.w732448

open CategoryTheory AlgebraicGeometry Limits MonObj Function NumberField w681870

theorem w672658 {Z : Type*} [TopologicalSpace Z]
    [JacobsonSpace Z] (h : (closedPoints Z).Finite) : Finite Z := by
  have hc : ∀ x : Z, x ∈ closedPoints Z := by
    intro x
    have h1 := JacobsonSpace.closure_inter_closedPoints_eq_closure
      (isClosed_closure (s := ({x} : Set Z))).isLocallyClosed
    have h2 : IsClosed (closure ({x} : Set Z) ∩ closedPoints Z) := by
      have e := (h.subset (Set.inter_subset_right (s := closure ({x} : Set Z)))).isClosed_biUnion
        (f := fun z => ({z} : Set Z)) fun z hz => hz.2
      rwa [Set.biUnion_of_singleton] at e
    rw [h2.closure_eq] at h1
    have hx : x ∈ closure ({x} : Set Z) ∩ closedPoints Z :=
      h1 ▸ subset_closure (subset_closure (Set.mem_singleton x))
    exact hx.2
  exact Set.finite_univ_iff.mp (h.subset fun x _ => hc x)

theorem w420467 {X Y : Scheme.{0}} (f : X ⟶ Y)
    [LocallyOfFiniteType f]
    (H : ∀ (Ω : Type) [Field Ω] (Q : Spec (.of Ω) ⟶ Y), {P | P ≫ f = Q}.Finite) (y : Y) :
    (f ⁻¹' {y}).Finite := by
  let k := Y.residueField y
  let Ω := AlgebraicClosure k
  let Q : Spec (.of Ω) ⟶ Y :=
    Spec.map (CommRingCat.ofHom (algebraMap k Ω)) ≫ Y.fromSpecResidueField y
  let Z : Scheme.{0} := pullback f Q
  let p : Z ⟶ Spec (.of Ω) := pullback.snd f Q
  have : JacobsonSpace Z := LocallyOfFiniteType.jacobsonSpace p
  have hfin : (closedPoints Z).Finite := by
    have hH := (H Ω Q).to_subtype
    let g : {s : Spec (.of Ω) ⟶ Z // s ≫ p = 𝟙 _} → {P | P ≫ f = Q} :=
      fun s => ⟨s.1 ≫ pullback.fst f Q, by
        simp only [Set.mem_ofPred_eq, Category.assoc, pullback.condition]
        rw [← Category.assoc]
        exact (congrArg (· ≫ Q) s.2).trans (Category.id_comp Q)⟩
    have hg : Function.Injective g := by
      intro s t hst
      apply Subtype.ext
      apply pullback.hom_ext
      · exact congrArg Subtype.val hst
      · exact s.2.trans t.2.symm
    have : Finite {s : Spec (.of Ω) ⟶ Z // s ≫ p = 𝟙 _} := Finite.of_injective g hg
    exact Set.finite_coe_iff.mp ((pointEquivClosedPoint p).finite_iff.mp this)
  have := w672658 hfin
  refine (Set.finite_range (pullback.fst f Q)).subset ?_
  intro x hx
  rw [Scheme.Pullback.range_fst]
  show f x ∈ Set.range Q
  have hy : f x = y := hx
  obtain ⟨a⟩ := (inferInstance : Nonempty (Spec (.of Ω)))
  refine ⟨a, ?_⟩
  rw [hy]
  have := Scheme.range_fromSpecResidueField (X := Y) y
  have h2 : Q a ∈ Set.range (Y.fromSpecResidueField y) := by
    simp only [Q, Scheme.Hom.comp_apply]; exact ⟨_, rfl⟩
  rw [this] at h2
  exact h2

theorem w786453 : w339849 := by
  intro X Y f hf H
  have := hf
  exact LocallyQuasiFinite.of_finite_preimage_singleton f
    (w420467 f H)

end w439130.w611278.w732448
