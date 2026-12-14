import Mathlib
import P.M33870
import P.M27301

namespace v648205

namespace w507089

namespace v043024

open NumberField NumberField.InfinitePlace Filter Topology

variable (K M : Type) [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M]
  [IsGalois K M] (m : Ideal (𝓞 K))

def w922367 : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K)) :=
  {v | IsCoprime v.asIdeal m ∧ w139705 K M m v.asIdeal ⊤}

def w514429 : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K)) :=
  {v | IsCoprime v.asIdeal m ∧ ∃ Q : Ideal (𝓞 M), Q.IsMaximal ∧ Ideal.relNorm (𝓞 K) Q = v.asIdeal}

end v043024

end w507089

end v648205
