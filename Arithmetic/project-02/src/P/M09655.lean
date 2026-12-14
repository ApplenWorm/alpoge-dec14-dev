import P.M82706
noncomputable section
namespace w439130.w893729.w052580
open CategoryTheory AlgebraicGeometry w285463

namespace w896796

lemma w504215 {R S : CommRingCat} (φ : R ⟶ S) (p : Spec S) :
    (Spec.map φ p).asIdeal = Ideal.comap φ.hom p.asIdeal := by
  rw [Spec.map_base]
  rfl

end w896796

open w896796 in
theorem w896796 : w580259 := by
  intro A _ 𝒳 f U hU _ y b hf
  constructor
  · rintro ⟨Y, u, v, z, hu, w573381, huv, hz, hX⟩
    have w453528 : z ∈ u ⁻¹ᵁ U := by
      change u z ∈ U
      rw [hz]; exact y.2
    obtain ⟨W, hW, w925840, w890660⟩ := exists_isAffineOpen_mem_and_subset w453528
    have hWU : W ≤ u ⁻¹ᵁ U := w890660
    let w656764 : Γ(𝒳, U) ⟶ Γ(Y, W) := u.appLE U W hWU
    let w909415 : CommRingCat.of (w907624 b) ⟶ Γ(Y, W) := Spec.preimage (hW.fromSpec ≫ v)
    have w910205 : Spec.map w909415 = hW.fromSpec ≫ v := Spec.map_preimage _
    have w020529 : Spec.map w656764 ≫ hU.fromSpec = hW.fromSpec ≫ u := IsAffineOpen.SpecMap_appLE_fromSpec u hU hW hWU
    let w085161 : W := ⟨z, w925840⟩
    let w518100 : Spec Γ(Y, W) := hW.primeIdealOf w085161
    have hpW : hW.fromSpec w518100 = z := hW.fromSpec_primeIdealOf w085161
    have e1 : Spec.map w656764 ≫ spec (algebraMap A Γ(𝒳, U)) = hW.fromSpec ≫ u ≫ f := by
      rw [← hf, ← Category.assoc, w020529, Category.assoc]
    have key : Spec.map (CommRingCat.ofHom (w656764.hom.comp (algebraMap A Γ(𝒳, U)))) =
        Spec.map (CommRingCat.ofHom (w909415.hom.comp (algebraMap A (w907624 b)))) := by
      rw [CommRingCat.ofHom_comp, CommRingCat.ofHom_comp, Spec.map_comp, Spec.map_comp,
        CommRingCat.ofHom_hom, CommRingCat.ofHom_hom, w910205, Category.assoc, ← huv]
      exact e1
    have h1 : Spec.map w656764 w518100 = hU.primeIdealOf y := by
      apply hU.fromSpec.isOpenEmbedding.injective
      rw [hU.fromSpec_primeIdealOf, ← Scheme.Hom.comp_apply, w020529, Scheme.Hom.comp_apply, hpW]
      exact hz
    have h2 : v z = Spec.map w909415 w518100 := by
      rw [w910205, Scheme.Hom.comp_apply, hpW]
    have := hu
    refine ⟨Γ(Y, W), inferInstance, w656764.hom, w909415.hom, w518100.asIdeal,
      Etale.etale_appLE u hU hW hWU, ?_, ?_, inferInstance, ?_, ?_⟩
    · have := w573381
      have : Etale (Spec.map w909415) := by rw [w910205]; infer_instance
      exact (HasRingHomProperty.Spec_iff (P := @Etale)).mp this
    · simpa using congrArg CommRingCat.Hom.hom (Spec.map_injective key)
    · exact (w504215 w656764 w518100).symm.trans (congrArg PrimeSpectrum.asIdeal h1)
    · intro j
      have h3 := w504215 w909415 w518100
      have := hX j
      rw [h2, h3] at this
      exact this
  · rintro ⟨B', _, w656764, w909415, q', hu, w573381, huv, hq', hcomap, hX⟩
    let w476996 : Spec (.of B') := (show PrimeSpectrum B' from ⟨q', hq'⟩)
    have w808970 : w476996.asIdeal = q' := rfl
    refine ⟨Spec (.of B'), spec w656764 ≫ hU.fromSpec, spec w909415, w476996, ?_, ?_, ?_, ?_, ?_⟩
    · have : Etale (spec w656764) := (HasRingHomProperty.Spec_iff (P := @Etale)).mpr hu
      infer_instance
    · exact (HasRingHomProperty.Spec_iff (P := @Etale)).mpr w573381
    · rw [Category.assoc, hf]
      simp only [spec, ← Spec.map_comp]
      congr 1
      ext1
      exact huv
    · rw [Scheme.Hom.comp_apply]
      have : spec w656764 w476996 = hU.primeIdealOf y :=
        PrimeSpectrum.ext (by rw [spec, w504215, w808970]; exact hcomap)
      rw [this, hU.fromSpec_primeIdealOf]
    · intro j
      rw [spec, w504215, w808970]
      exact hX j

end w439130.w893729.w052580
