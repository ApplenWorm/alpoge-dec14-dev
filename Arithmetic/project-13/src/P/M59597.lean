import P.M18719

section

noncomputable section
namespace w439130.w385435
open Module Real NumberField Matrix w351061
variable {K K' : Type} [Field K] [NumberField K] [Field K'] [NumberField K'] {n : ℕ}

namespace v100803
variable (g : v100803 K n)
def v319926 (x : Fin n → K) : ℝ := (∑ᶠ v, log (⨆ j, size v ((g.A v *ᵥ x) j) * exp (g.y v j))) /
    finrank ℚ K
end v100803

end w439130.w385435
