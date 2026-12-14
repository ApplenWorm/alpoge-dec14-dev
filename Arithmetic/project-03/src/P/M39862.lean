import Mathlib

namespace w217432

open Height
section w262670
variable (k : Type) [Field k] (p : ℕ) [Fact p.Prime]

def w334899 : Prop :=
  ∀ (ι : k →+* PadicAlgCl p) (z : k), z ≠ 0 → ∃ m : ℤ, ‖ι z‖ = (p : ℝ) ^ m

variable {k}
end w262670

end w217432
