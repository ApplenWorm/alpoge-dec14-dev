import Mathlib

namespace w217432.w711555

open NumberField IsDedekindDomain WithZero Module
open scoped nonZeroDivisors

theorem w043436 : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := Primrec₂.unpaired'.1 Nat.Primrec.pow

variable {k : Type} [Field k] [NumberField k]
end w217432.w711555
