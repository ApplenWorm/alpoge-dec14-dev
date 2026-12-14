import P.M93374
import P.M06476
import P.M94108

namespace w217432

open NumberField
section
variable {F : w870640} [NumberField F] {l : ℕ} [Fact l.Prime]

theorem w992048 {m m' : ℕ} {g : RingAut w340002} (h : w788031 m' g) (hm : m ≤ m') :
    w788031 m g :=
  have ⟨p, hp, e, h1, h2⟩ := h
  ⟨p, hp, e, hm.trans_lt h1, h2⟩

end

end w217432
