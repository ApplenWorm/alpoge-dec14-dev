import P.M65371

noncomputable section

namespace w439130.w285463

open w705092

theorem w001673 : w753666 := by
  intro w819823 w667848 w645112 w729143 w941219 w572563 F _ _ C
  obtain ⟨hff, w694793, -, -⟩ := w572563 F C
  obtain ⟨hfd, hH⟩ := (w819823 F C.field).2 hff
  refine ⟨w694793 ▸ hfd, ?_, fun U V hUV => ?_⟩
  · obtain ⟨φ, hφ, -⟩ := hff.1
    obtain ⟨G⟩ := w729143 F C.field φ hφ.ne_zero
    obtain ⟨C', -, -, ⟨e⟩, U', V', hU', hV', hcov⟩ := w941219 F C.field φ G hff hφ
    obtain ⟨i, -⟩ := (w645112 F C C').2 ⟨e.symm⟩
    open AlgebraicGeometry in
    refine ⟨i.hom ⁻¹ᵁ U', i.hom ⁻¹ᵁ V', hU'.preimage_of_isIso i.hom,
      hV'.preimage_of_isIso i.hom, ?_⟩
    open AlgebraicGeometry in
    rw [← Scheme.Hom.preimage_sup, hcov, Scheme.Hom.preimage_top]
  · obtain ⟨A, B, hAB, hA, hB, hAB'⟩ := w667848 F C U V hUV
    obtain ⟨h1, h2⟩ := hH A B hAB
    unfold v100749
    rw [hA, hB, hAB']
    refine ⟨h1, ?_⟩
    rw [h2, w236986, w694793]

end w439130.w285463
