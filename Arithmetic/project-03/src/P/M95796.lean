module
public import P.M86687

@[expose] public section

noncomputable section
namespace w439130.v262029.w988133.v645707
open w439130.V.v817492
open Fintype (card)

theorem w216407 (w784412 : w564701) (hroots : w724495) (w477261 : w758839)
    (htan : w587623) (hint : w715780) : w530017 := by
  intro place w543663 ext a G G' w424931 w795580 γ σ Ω _ _ _ _ _ _ s r g 𝒮 ρ e c t ϑ hcard hsize hvalid hreg hind
  obtain ⟨κ, hc, D, hfg, w217862⟩ := w477261 w543663 w784412 γ σ Ω s r 𝒮 c t ϑ hreg hind
  have hs : s ≤ card σ := by simpa using Fintype.card_le_of_embedding e
  choose q hq using fun b => hint place w543663 ext w784412 hroots a G G' w424931 w795580 γ σ Ω s r g 𝒮 ρ c κ hc (D b) hfg
    hs hcard hsize
  refine ⟨fun b k => (D b ⟨c k, hc k⟩ : Ω), q, t, ϑ, fun b I l k => (hq b).1 I l k, hreg, w217862, ?_⟩
  intro S' _ _ t' w769879 _ w537471 b
  exact ⟨htan w543663 ext w784412 hroots γ σ Ω s r 𝒮 ρ e c κ hc (D b) hfg hvalid S' t' w769879 w537471,
    fun I y hI w573381 l => (hq b).2 S' t' w769879 w537471 I y hI w573381 l⟩

end w439130.v262029.w988133.v645707
