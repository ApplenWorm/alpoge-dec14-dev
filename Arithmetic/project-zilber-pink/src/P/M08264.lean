import Mathlib
import P.M33870
import P.M58045

namespace v648205

namespace w052580

open NumberField NumberField.InfinitePlace IsDedekindDomain Complex

open scoped Classical in
noncomputable def w005992 (N : ℕ) (K : Type*) [Field K] [NumberField K] (n : ℕ) : ℝ :=
  ∑ᶠ v : HeightOneSpectrum (𝓞 K), ∑ k ∈ Finset.Icc 1 n,
    if (N : 𝓞 K) ∈ v.asIdeal ∧ Ideal.absNorm v.asIdeal ^ k = n then
      Real.log (Ideal.absNorm v.asIdeal) else 0

open scoped Classical in
noncomputable def w776069 (N : ℕ) (K : Type*) [Field K] [NumberField K] (s : ℂ) : ℂ :=
  ∏ᶠ v : HeightOneSpectrum (𝓞 K),
    if (N : 𝓞 K) ∈ v.asIdeal then 1 - (Ideal.absNorm v.asIdeal : ℂ) ^ (-s) else 1

noncomputable def w543472 (hFE : w230043) (K : Type) [Field K] [NumberField K] (s : ℂ) : ℂ :=
  v481545.w700534 hFE K s * ((|(discr K : ℝ)| : ℝ) : ℂ) ^ (-s / 2) *
    (Gammaℝ s)⁻¹ ^ nrRealPlaces K * (Gammaℂ s)⁻¹ ^ nrComplexPlaces K

noncomputable def w180528 (hFE : w230043) (K : Type) [Field K] [NumberField K] : ℂ → ℂ :=
  dslope (w543472 hFE K) 0

end w052580

end v648205
