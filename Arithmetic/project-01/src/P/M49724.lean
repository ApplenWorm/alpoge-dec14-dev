import Mathlib
import P.M34023

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w510821.C

open MvPolynomial
open w598703 (w627172)

noncomputable section

def w424432 : Prop :=
  ∀ (n : ℕ) (w450000 : IntermediateField ℚ ℂ), (∀ z : ℂ, IsAlgebraic w450000 z → z ∈ w450000) → ∀ ξ : Fin n → ℂ,
    (Ideal.map (MvPolynomial.map (algebraMap w450000 ℂ))
      (RingHom.ker (aeval ξ : MvPolynomial (Fin n) w450000 →ₐ[w450000] ℂ))).IsPrime ∧
    w211692.w455328 (Ideal.map (MvPolynomial.map (algebraMap w450000 ℂ))
      (RingHom.ker (aeval ξ : MvPolynomial (Fin n) w450000 →ₐ[w450000] ℂ))) = w627172 w450000 ξ

end

end w510821.C
