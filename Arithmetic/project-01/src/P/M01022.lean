import P.M38740
set_option autoImplicit false

namespace w985791

def w191459 : Prop := ∀ δ, 2 ≤ δ → ∃ c κ : ℕ, ∀ (K : Type) [Field K] [NumberField K] (f : w201436 K 2 δ) (x : Fin 3 → K),
  x ≠ 0 → ¬ f.v930451 x → 1 ≤ (δ : ℝ) ^ (c * Module.finrank ℚ K ^ κ) * f.v599583 x

end w985791
