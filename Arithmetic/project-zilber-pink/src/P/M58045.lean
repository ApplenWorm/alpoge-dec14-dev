import Mathlib
import P.M33870
import P.M20871

namespace v648205

open NumberField NumberField.InfinitePlace IsDedekindDomain Complex

namespace w043154

variable {K : Type*} [Field K] [NumberField K]

noncomputable def v471415 (c : w043154 K) (n : ℕ) : ℂ :=
  ∑ᶠ v : HeightOneSpectrum (𝓞 K), ∑ k ∈ Finset.Icc 1 n,
    if Ideal.absNorm v.asIdeal ^ k = n then
      c.toFun v.asIdeal ^ k * (Real.log (Ideal.absNorm v.asIdeal) : ℂ) else 0

variable (K) in
def v122109 : w043154 K where
  toFun _ := 1
  modulus := ⊤
  w340140 := ∅
  w980209 := top_ne_bot
  map_top := rfl
  map_mul _ _ := (mul_one 1).symm
  norm_le_one _ := by simp
  eq_zero_iff I _ := by
    simp only [one_ne_zero, false_iff, not_not]
    exact Ideal.isCoprime_iff_sup_eq.mpr (by simp)
  map_span _ _ _ := by simp

end w043154

namespace v481545

noncomputable def w253713 (K : Type*) [Field K] [NumberField K] (n : ℕ) : ℝ :=
  ∑ᶠ v : HeightOneSpectrum (𝓞 K), ∑ k ∈ Finset.Icc 1 n,
    if Ideal.absNorm v.asIdeal ^ k = n then Real.log (Ideal.absNorm v.asIdeal) else 0

noncomputable def w700534 (hFE : w230043) (K : Type) [Field K] [NumberField K] : ℂ → ℂ :=
  (hFE K).choose

variable (hFE : w230043) (K : Type) [Field K] [NumberField K]

theorem w467062 : Differentiable ℂ (w700534 hFE K) :=
  (hFE K).choose_spec.1

theorem w481830 (s : ℂ) : w700534 hFE K (1 - s) = w700534 hFE K s :=
  (hFE K).choose_spec.2.1 s

theorem w173907 {s : ℂ} (hs : 1 < s.re) : w700534 hFE K s = s * (s - 1) *
    ((|(discr K : ℝ)| : ℝ) : ℂ) ^ (s / 2) * Gammaℝ s ^ nrRealPlaces K *
      Gammaℂ s ^ nrComplexPlaces K * dedekindZeta K s :=
  (hFE K).choose_spec.2.2 s hs

end v481545

end v648205
