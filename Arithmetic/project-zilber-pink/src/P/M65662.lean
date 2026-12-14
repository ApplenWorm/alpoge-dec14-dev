import P.M62577

noncomputable section
namespace w439130.v262029.v819083.w623282
open MvPolynomial NumberField Module w439130.V w439130.V.w618655 w439130.V.v817492
open w351061 (ht)
open Fintype (card)

theorem w381713 : w636391 := by
  intro hS F γ σ ι κ _ _ _ _ _ _ _ s r n M 𝒮 ρ c Y hι hY hW w050337
  obtain ⟨E, _, _, _, y, w795580, w774704, hy⟩ := hS γ ι κ F M M Y c hι hY w050337
  obtain ⟨z, q, t₀, w741417, hw, hz, hq⟩ := hW E (algebraMap F E ∘ c) y hy
  classical
  refine ⟨E, inferInstance, inferInstance, inferInstance, Finset.univ.image y, z, q, t₀, w741417, hw, w795580,
    Finset.card_image_le.trans (by simpa using hι), ?_, ?_, ?_⟩
  · simpa using w774704
  · intro b k
    obtain ⟨l, hl⟩ := hz b k
    exact Finset.mem_image.2 ⟨l, Finset.mem_univ l, hl⟩
  · intro b I l k α
    simpa using hq b I l k α

end w439130.v262029.v819083.w623282
