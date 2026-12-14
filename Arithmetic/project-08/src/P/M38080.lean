module
public import P.M94103

@[expose] public section

namespace w387988

open IsDedekindDomain NumberField

theorem w508204 : w993758 := by
  intro w969528 w864562 F _ _ W p K hΔ hp w739633 hK w903114
  by_cases h : ∃ v : HeightOneSpectrum (𝓞 F), v.valuation F (p : F) < 1 ∧ 1 < v.valuation F (w420111 W)
  · exact w969528 F W p K hΔ hp w739633 hK h w903114
  · push Not at h
    exact w864562 F W p K hΔ hp w739633 hK h w903114

end w387988
