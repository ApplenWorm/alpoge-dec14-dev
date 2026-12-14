import P.M38740
set_option autoImplicit false

namespace w624930

def v721114 : Prop := ∀ N δ d, 2 ≤ δ → ∃ B : ℕ, ∀ (K : Type) [Field K] [NumberField K] (f : w985791.w201436 K N δ),
  Module.finrank ℚ K ≤ d → {x : Projectivization K (Fin (N + 1) → K) | B * f.v599583 x.rep ≤ 1}.encard ≤ B

end w624930
