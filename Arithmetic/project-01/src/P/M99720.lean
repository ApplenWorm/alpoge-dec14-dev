module
public import P.M00119

@[expose] public section

noncomputable section
namespace w439130.w611278.w681870.w421552
open CategoryTheory AlgebraicGeometry

private lemma w560542 {L : Type} [Field L] (A : w864268 L) :
    A.toOver.left.fromSpecStalk (genericPoint _) ≫ A.toOver.hom =
      Spec.map (CommRingCat.ofHom (algebraMap L A.v777681)) := by
  apply ext_of_isAffine
  rw [← cancel_epi (Scheme.ΓSpecIso (.of L)).inv,
    ← Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (algebraMap L A.v777681)),
    Scheme.Hom.comp_appTop, Scheme.fromSpecStalk_appTop]
  rfl

public theorem w760359 : w382298 := by
  intro L _ A O hO
  have hV : ValuativeCriterion.Existence A.toOver.hom := by
    have h : (ValuativeCriterion.Existence ⊓ @QuasiCompact) A.toOver.hom := by
      rw [← UniversallyClosed.eq_valuativeCriterion]; infer_instance
    exact h.1
  let c : L →+* O := (algebraMap L A.v777681).codRestrict O hO
  let S : ValuativeCommSq A.toOver.hom :=
    { R := O, K := A.v777681, i₁ := A.toOver.left.fromSpecStalk (genericPoint _),
      i₂ := Spec.map (CommRingCat.ofHom c),
      commSq := ⟨by rw [w560542, ← Spec.map_comp]; rfl⟩ }
  obtain ⟨l⟩ := (hV S).exists_lift
  exact ⟨l.l, l.fac_left⟩

end w439130.w611278.w681870.w421552
