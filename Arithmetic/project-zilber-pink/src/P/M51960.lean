import P.M59878
import P.M63039
import P.M53357

namespace w439130.v819083
open w439130.V w439130.V.v817492 w161328

theorem w095229 : w402879 := by
  intro w862524 w204204 hsum w725415 w626462 w492436 w199242 w688936 w579154 w362659 w242168 w857383 g P T m k N f 𝒞 p s w637352 w982678 h𝒞 _ hps
    F _ _ y hy
  obtain ⟨w350180, -, w947525⟩ := w204204 (g + 1)
  obtain ⟨-, -, -, w424931⟩ := w947525 (w522146 (g + 1)) w350180
  have hKM := w492436 (g + 1) _ _ (w424931 0 _ fun _ => le_rfl)
  have h12 := w424931 1 _ fun _ => le_rfl
  have w528673 := w626462 (g + 1) _ _ h12
  have h23 := w424931 2 _ fun _ => le_rfl
  have hm : m ≤ g := by have := h𝒞.1; omega
  obtain ⟨w839725, w633919, w355375, hC⟩ := w140324 w204204 hm
  exact w964941 hsum w725415 (w688936 (g + 1) _ _ h23 w528673 (w199242 (g + 1) _ _ h12 hKM))
    (w579154 (g + 1) _ _ h23 w528673) (w362659 _ (g + 1) _ _ h23 w528673 (w242168 w862524 _ w857383)) w637352 w982678 h𝒞 hps F hy
    (by have := w982678.1; omega) w839725 w633919 w355375 (w370836 w862524 F _) fun R hR => w583619 w862524 F (hC R hR)

end w439130.v819083
