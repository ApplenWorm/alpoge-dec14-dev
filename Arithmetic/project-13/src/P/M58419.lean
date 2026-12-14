import P.M94137
import P.M23309

noncomputable section
namespace w439130.D
open NumberField Polynomial w357961 w357961.w560388.w846893
open w357961.w080701 (w702044)

section
variable {R : Type} [CommRing R]
end

def w933866 {p : ℕ} [Fact p.Prime] {K : Type} [CommRing K] : WittVector p K →+* K :=
  WittVector.constantCoeff

end w439130.D
