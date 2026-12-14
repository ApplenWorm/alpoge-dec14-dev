import P.M58419
import P.M98778

namespace w439130.w495104
open NumberField Polynomial
section
variable {F : Type} [Field F]
variable [NumberField F]
noncomputable def v088786 (P : MvPolynomial (Fin 2) F) : ℝ := ∑ m ∈ P.support, w351061.ht (P.coeff m)
end

end w439130.w495104
