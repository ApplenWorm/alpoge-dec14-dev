import P.M35996
import P.M88644
import P.M65572
import P.M91745
import P.M86228
import P.M53115

noncomputable section

namespace w439130.w705092.Cone

open MvPolynomial Module w439130.V w439130.V.w618655 w374723
open MvPolynomial Module w439130.V w439130.V.w618655 w374723

theorem w534798 : w680806 := by
  intro w877461 hPL hSP n X O
  obtain ⟨⟨s, hs⟩, hP⟩ := w877461 n X
  obtain ⟨d, y, T, hinj, h0, h1, htop, hyT, -⟩ := hP s hs
  let C : w374723.w931289 d :=
    { K := X.K, n := n, y := y, T := T, D := X.D, injective := hinj, zero := h0, one := h1,
      top := htop, basis := hyT ▸ X.basis, dual := hyT ▸ X.dual }
  have hC : C.τ = X.τ := hyT
  obtain ⟨hq, hl⟩ := hPL d C O
  rw [hC] at hq hl
  exact ⟨hq, hl, fun π hπ w157548 hlt => hSP d C O π w157548 hπ hlt⟩

end w439130.w705092.Cone
