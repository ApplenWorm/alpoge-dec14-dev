module
public import P.M66912

@[expose] public section

namespace w387988.v622112

open w351061 IsDedekindDomain NumberField

theorem w330529 {L : Type} [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L)) :
    0 < w191320 (F := ℚ) w := by
  exact Ideal.ramificationIdx_pos w.asIdeal (𝓞 ℚ)

end w387988.v622112
