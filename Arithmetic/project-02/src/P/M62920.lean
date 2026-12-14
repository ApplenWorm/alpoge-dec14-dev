module
public import P.M04836

@[expose] public section

noncomputable section
namespace w439130.v262029.w374723.Field.v155653
open MvPolynomial

namespace w314936

theorem w760376 {τ ν L : Type} [Fintype ν] [DecidableEq ν] [CommRing L] (w : τ → L)
    (p : ν → ν → MvPolynomial τ ℤ) :
    aeval w (Matrix.of p).det = (Matrix.of fun i j => aeval w (p i j)).det := by
  rw [AlgHom.map_det]
  rfl

end w314936

theorem w610986 : w755619 := by
  intro σ ν K F _ _ _ _ _ ρ x' x hx w557112 h0
  apply w557112
  rw [← w314936.w760376] at h0 ⊢
  exact hx _ h0

end w439130.v262029.w374723.Field.v155653
