module
public import P.M71087
public import P.M66040

@[expose] public section

namespace w439130.w409989.w451509

open w351061

def w320756 (K : ℕ → ℕ) : Prop := ∀ n : ℕ, w481361 (1 / ((n : ℝ) + 1)) (K n)

def w710278 (T : ℕ → ℕ → ℕ) : Prop :=
  ∀ q t : ℕ, 3 ≤ q → w439130.w000119.w706379 1 q (1 / ((t : ℝ) + 1)) (T q t)

end w439130.w409989.w451509
