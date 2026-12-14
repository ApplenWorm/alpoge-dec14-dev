module

public import P.M18644

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace w920300.v493898.w008961

open w357961 w357961.w080701 w357961.w560388 w903466 w920300.w047857

theorem w684230 {𝔅 Γ : Type} [Fintype 𝔅] [DecidableEq 𝔅] [Fintype Γ] [Nonempty Γ] {Z : w131897 → 𝔅 → Γ}
    (w512847 : w369767 Z) (β : 𝔅) : w369767 fun ω => Z ω β :=
  ((w834876 (E := fun α ω => Z ω α)).1 w512847).1 β

end w920300.v493898.w008961

