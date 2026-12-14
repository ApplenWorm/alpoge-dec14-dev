import Mathlib
import P.M33870
import P.M20871
import P.M58045

namespace v648205
namespace w636409

open NumberField IsDedekindDomain

noncomputable section

variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]

def w043416 (hr : w590000) (ψ : Gal(L/K) →* ℂˣ) : w043154 K :=
  (hr K L ψ).choose

variable (K L) in
def w203552 : Finset (Gal(L/K) →* ℂˣ) :=
  (Set.finite_univ : (Set.univ : Set (Gal(L/K) →* ℂˣ)).Finite).toFinset

def w450570 (hr : w590000) (σ : Gal(L/K)) (n : ℕ) : ℂ :=
  ∑ ψ ∈ w203552 K L, (starRingEnd ℂ) ((ψ σ : ℂˣ) : ℂ) * (w043416 hr ψ).v471415 n

open scoped Classical in
def w294454 (σ : Gal(L/K)) (n : ℕ) : ℝ :=
  ∑ᶠ v : HeightOneSpectrum (𝓞 K), ∑ k ∈ Finset.Icc 1 n,
    if Ideal.absNorm v.asIdeal ^ k = n ∧ ∃ τ : Gal(L/K), τ ^ k = σ ∧ v ∈ w698405 τ then
      Real.log (Ideal.absNorm v.asIdeal) else 0

def w199976 (σ : Gal(L/K)) (n : ℕ) : ℕ :=
  {v ∈ w698405 σ | Ideal.absNorm v.asIdeal = n}.ncard

end

end w636409
end v648205
