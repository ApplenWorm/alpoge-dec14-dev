import Mathlib
import P.M33870
import P.M20871
import P.M58045
import P.M71685

namespace v648205
namespace w636409

open NumberField IsDedekindDomain

noncomputable section

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]

def w154636 (hr : w590000) (σ : Gal(L/K)) (v : HeightOneSpectrum (𝓞 K)) (k : ℕ) : ℂ :=
  ∑ ψ ∈ w203552 K L, (starRingEnd ℂ) ((ψ σ : ℂˣ) : ℂ) * (w043416 hr ψ).toFun v.asIdeal ^ k

variable (K L) in
def w133686 : Set (HeightOneSpectrum (𝓞 K)) :=
  {v | ∀ Q : Ideal (𝓞 L), Q.IsMaximal → Q.under (𝓞 K) = v.asIdeal → Q.inertia Gal(L/K) ≠ ⊥}

end

end w636409
end v648205
