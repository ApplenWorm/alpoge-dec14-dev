import P.M38740
set_option autoImplicit false

namespace w740347

def v419420 : Prop := ∀ N δ d, 2 ≤ δ → ∃ B : ℕ, ∀ (K : Type) [Field K] [NumberField K] (f : w985791.w201436 K N δ),
  Module.finrank ℚ K ≤ d → {x : Projectivization K (Fin (N + 1) → K) | f.v930451 x.rep}.encard ≤ B

end w740347
