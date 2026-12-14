module
public import P.M46644

@[expose] public section

namespace w387988.w875162.w457474

theorem w284821 (hS : w984954) (hT : w005707)
    (hI : w908739) (hF : w348765) (hB : w590575) (hC : w067124)
    (hBD : w240886) (hCD : w378171) (hBC : w747612) (w491196 : w555057) :
    w040766 := by
  intro w990074 w147088 p _ Λ A hp w418967 w740289 w968821
  have w807590 := hF (hI w990074) (hT w147088 hS)
  rcases w740289 with ⟨ν, hν, rfl⟩ | ⟨J, w513829, rfl⟩
  · exact hBC w807590 hB (hBD w147088 hS) p Λ ν hp w418967 hν fun μ hμ h => w968821 μ hμ h
  · exact w491196 w807590 hC (hCD w147088 hS) p Λ J hp w418967 w513829

end w387988.w875162.w457474
