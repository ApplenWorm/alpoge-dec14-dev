import P.M71087
import P.M91011

namespace w403962

open w351061

theorem w555192 (h : w620450) : w477406 :=
  fun P m k N f hf d ε hε =>
    let ⟨U, hU⟩ := h P m k N f hf ε hε
    let ⟨C, hC⟩ := hU d
    ⟨U, C, hC⟩

end w403962
