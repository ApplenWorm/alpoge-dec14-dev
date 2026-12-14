import P.M65371

noncomputable section

namespace w439130.w285463

open w705092

namespace w807282

open CategoryTheory AlgebraicGeometry

variable {X Y : Scheme.{0}} [IsIntegral X] [IsIntegral Y]

lemma gen (e : X ≅ Y) : e.hom (genericPoint X) = genericPoint Y :=
  genericPoint_eq_of_isOpenImmersion e.hom

def w138733 (e : X ≅ Y) : Y.functionField ⟶ X.functionField :=
  Y.presheaf.stalkSpecializes (specializes_of_eq (gen e)) ≫ e.hom.stalkMap (genericPoint X)

instance (e : X ≅ Y) : IsIso (w138733 e) := by
  have : IsIso (Y.presheaf.stalkSpecializes (specializes_of_eq (gen e))) :=
    (Y.presheaf.stalkCongr (Inseparable.of_eq (gen e)).symm).isIso_hom
  unfold w138733
  infer_instance

lemma w151849 (e : X ≅ Y) (U : Y.Opens) (hU : genericPoint Y ∈ U) :
    Y.presheaf.germ U _ hU ≫ w138733 e =
      e.hom.app U ≫ X.presheaf.germ (e.hom ⁻¹ᵁ U) (genericPoint X)
        (by show e.hom (genericPoint X) ∈ U; rw [gen e]; exact hU) := by
  rw [w138733, TopCat.Presheaf.germ_stalkSpecializes_assoc]
  exact Scheme.Hom.germ_stalkMap e.hom U (genericPoint X) _

instance w354250 : IsDominant (X.fromSpecStalk (genericPoint X)) := by
  refine ⟨Dense.mono ?_ (dense_iff_closure_eq.mpr (isGenericPoint_def.1 (genericPoint_spec X)))⟩
  rintro _ rfl
  rw [Scheme.range_fromSpecStalk]
  exact specializes_rfl

end w807282

theorem w807282 : w196717 := by
  open CategoryTheory AlgebraicGeometry in
  intro w855606 F _ C C'
  constructor
  · rintro ⟨e, he⟩
    let i := CategoryTheory.asIso (w807282.w138733 e)
    have hc : ∀ r : F, i.hom (algebraMap F C'.field r) = algebraMap F C.field r := by
      intro r
      show (i.hom).hom ((v996365 C'.hom) r) = v996365 C.hom r
      have key := w807282.w151849 e ⊤ trivial
      have h2 : (Scheme.ΓSpecIso (.of F)).inv ≫ C'.hom.appTop ≫
          C'.X.presheaf.germ ⊤ (genericPoint C'.X) trivial ≫ w807282.w138733 e =
          (Scheme.ΓSpecIso (.of F)).inv ≫ (e.hom ≫ C'.hom).appTop ≫
            C.X.presheaf.germ ⊤ (genericPoint C.X) trivial := by
        rw [key, Scheme.Hom.comp_appTop, Category.assoc]
        rfl
      rw [← he]
      exact congrArg (fun φ => CommRingCat.Hom.hom φ r) h2
    exact ⟨(AlgEquiv.ofRingEquiv (f := i.commRingCatIsoToRingEquiv) hc).symm⟩
  · rintro ⟨σ⟩
    obtain ⟨f, hf, hf'⟩ := w855606 F C C' σ.symm.toAlgHom
    obtain ⟨g, hg, hg'⟩ := w855606 F C' C σ.toAlgHom
    have hfg : f ≫ g = 𝟙 _ := by
      refine AlgebraicGeometry.ext_of_isDominant_of_isSeparated C.hom
        (by rw [Category.assoc, hg, hf, Category.id_comp]) (C.X.fromSpecStalk (genericPoint C.X)) ?_
      rw [reassoc_of% hf', hg', ← AlgebraicGeometry.Spec.map_comp_assoc, Category.comp_id]
      convert Category.id_comp _
      rw [← AlgebraicGeometry.Spec.map_id]
      congr 1
      ext x
      exact σ.symm_apply_apply x
    have hgf : g ≫ f = 𝟙 _ := by
      refine AlgebraicGeometry.ext_of_isDominant_of_isSeparated C'.hom
        (by rw [Category.assoc, hf, hg, Category.id_comp])
        (C'.X.fromSpecStalk (genericPoint C'.X)) ?_
      rw [reassoc_of% hg', hf', ← AlgebraicGeometry.Spec.map_comp_assoc, Category.comp_id]
      convert Category.id_comp _
      rw [← AlgebraicGeometry.Spec.map_id]
      congr 1
      ext x
      exact σ.apply_symm_apply x
    exact ⟨⟨f, g, hfg, hgf⟩, hf⟩

end w439130.w285463
