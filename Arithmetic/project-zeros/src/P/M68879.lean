import Mathlib
import P.M33870
import P.M15580

namespace v648205

namespace w507089

namespace v043024

open NumberField NumberField.InfinitePlace Filter Topology

variable {K M : Type} [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M] {m : Ideal (𝓞 K)}

noncomputable def w928857 (hm : m ≠ ⊥) [Finite (w471688 K M m)] (χ : w471688 K M m →* ℂˣ) :
    w043154 K where
  toFun := v396254 χ
  modulus := m
  w340140 := w056587 χ
  w980209 := hm
  map_top := w418709 χ
  map_mul := w726776 χ
  norm_le_one := w462620 χ
  eq_zero_iff := w181467 χ
  map_span := w675343 χ

end v043024

end w507089

end v648205
