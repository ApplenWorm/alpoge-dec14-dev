import P.M66415

noncomputable section

open Set Topology

namespace w439130.w705092.Core

private theorem w631196 {Y W B I : Type} [TopologicalSpace Y] [TopologicalSpace W]
    [TopologicalSpace B] [TopologicalSpace I] {a : Y → B} {b : W → B} (ha : Continuous a) {y : Y}
    (h : IsEvenlyCovered b (a y) I) : IsEvenlyCovered (w616531 a b) y I := by
  obtain ⟨hI, U, hyU, hU, w105713, H, hH⟩ := h
  have hmem : ∀ z : w616531 a b ⁻¹' (a ⁻¹' U), z.1.1.2 ∈ b ⁻¹' U := fun z => by
    have h1 : a z.1.1.1 ∈ U := z.2
    rw [mem_preimage, ← z.1.2]
    exact h1
  have w266882 : ∀ w : (a ⁻¹' U) × I, a w.1.1 = b (H.symm (⟨a w.1.1, w.1.2⟩, w.2)).1 := fun w => by
    rw [← hH, H.apply_symm_apply]
  refine ⟨hI, a ⁻¹' U, hyU, hU.preimage ha,
    hU.preimage (ha.comp (continuous_fst.comp continuous_subtype_val)), ?_⟩
  refine ⟨?_, ?_⟩
  · exact
      { toFun z := (⟨z.1.1.1, z.2⟩, (H ⟨z.1.1.2, hmem z⟩).2)
        invFun w := ⟨⟨(w.1.1, (H.symm (⟨a w.1.1, w.1.2⟩, w.2)).1), w266882 w⟩, w.1.2⟩
        left_inv z := by
          have he : ((⟨a z.1.1.1, z.2⟩, (H ⟨z.1.1.2, hmem z⟩).2) : U × I) = H ⟨z.1.1.2, hmem z⟩ :=
            Prod.ext (Subtype.ext ((hH _).trans z.1.2.symm).symm) rfl
          apply Subtype.ext; apply Subtype.ext
          simp only [he, Homeomorph.symm_apply_apply]
        right_inv w := by
          have he : (⟨(H.symm (⟨a w.1.1, w.1.2⟩, w.2)).1, hmem ⟨⟨(w.1.1, (H.symm (⟨a w.1.1, w.1.2⟩, w.2)).1),
              w266882 w⟩, w.1.2⟩⟩ : b ⁻¹' U) = H.symm (⟨a w.1.1, w.1.2⟩, w.2) := rfl
          simp only [he, Homeomorph.apply_symm_apply]
        continuous_toFun := by unfold w616531 at *; fun_prop
        continuous_invFun := by unfold w616531 at *; fun_prop }
  · intro; rfl

private theorem w330856 {Y W B : Type} (a : Y → B) (b : W → B) (y : Y) :
    (w616531 a b ⁻¹' {y}).encard = (b ⁻¹' {a y}).encard := by
  have hinj : InjOn (fun z : {z : Y × W // a z.1 = b z.2} => z.1.2) (w616531 a b ⁻¹' {y}) := by
    intro z hz w hw h
    simp only [mem_preimage, mem_singleton_iff, w616531] at hz hw
    exact Subtype.ext (Prod.ext (hz.trans hw.symm) h)
  have himage : (fun z : {z : Y × W // a z.1 = b z.2} => z.1.2) '' (w616531 a b ⁻¹' {y}) = b ⁻¹' {a y} := by
    ext e
    constructor
    · rintro ⟨z, hz, rfl⟩
      simp only [mem_preimage, mem_singleton_iff, w616531] at hz ⊢
      rw [← z.2, hz]
    · intro he
      exact ⟨⟨(y, e), (mem_singleton_iff.1 he).symm⟩, rfl, rfl⟩
  rw [← hinj.encard_image, himage]

theorem w909219 : w027173 := by
  intro k d Y W B _ _ _ C a b O ha w278159 hb
  have hcov : IsCoveringMapOn (w616531 a b) C.Ω := fun y hy =>
    (w631196 ha (hb (a y) (w278159 hy))).to_isEvenlyCovered_preimage
  refine ⟨hcov, fun hd => ⟨hcov, fun y hy => ?_⟩⟩
  rw [w330856, hd (a y) (w278159 hy)]

end w439130.w705092.Core
