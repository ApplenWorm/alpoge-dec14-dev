import P.M18547

noncomputable section

namespace w439130.w902588.v819083

open IntermediateField w647378 w975523

theorem w419974 : w709921 := by
  intro hK hV w611545 g hg Ω F _ _ _ _ hG
  have := hG.w482450
  have := hG.w482450.w026728
  have w819823 := w611545 g hg Ω F hG
  have w759487 : w856400 (AlgHom.id ℂ Ω).toRingHom (RingHom.id F) :=
    w374875 _ _ Function.surjective_id fun _ => rfl
  refine ⟨fun σ => ⟨fun h => ?_, fun ⟨j, hj⟩ μ hμ => ?_⟩, fun j => ?_, w819823.1, ?_,
    v879051 hK w819823.2.1 hG⟩
  · exact hK.descend g Ω F hG (by omega) σ.toRingEquiv h
  · have hσ : w856400 σ.toAlgHom.toRingHom (j : F →+* F) :=
      w374875 _ _ j.surjective hj
    exact (hμ Ω F (AlgHom.id ℂ Ω) σ.toAlgHom (RingHom.id F) j w759487 hσ).symm
  · obtain ⟨x, hx, -⟩ := hG.w482450.w059386
    obtain ⟨D, hD⟩ := hK.w482450.w348956 Ω F x fun c h => hx (h ▸ isAlgebraic_algebraMap c)
    let X : Frame Ω F := ⟨x, D, hD⟩
    exact hK.w860609 Ω F X (hG.w858492 ▸ hg) (hV g hg Ω F hG Ω F (AlgHom.id ℂ Ω) _ w759487 X) j
  · rw [eq_top_iff]
    intro f _
    have hf : f ∈ Submodule.span Ω (w960936 Ω F : Set F) := w819823.2.1 ▸ Submodule.mem_top
    have hle : Submodule.span Ω (w960936 Ω F : Set F) ≤
        (adjoin Ω (w960936 Ω F : Set F)).toSubalgebra.toSubmodule :=
      Submodule.span_le.mpr (subset_adjoin Ω _)
    exact hle hf

end w439130.w902588.v819083
