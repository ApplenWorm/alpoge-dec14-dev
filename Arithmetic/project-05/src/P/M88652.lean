module
public import P.M58571

@[expose] public section

namespace w439130.w409989.w451509

open w351061

def w902561 (c : ℕ → ℕ → ℕ) : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∀ j n : ℕ, 1 ≤ n →
    (n : ℝ) ^ ((k : ℝ) - 1 - 1 / ((j : ℝ) + 1)) ≤
      (c k j : ℝ) * (w856042 (∏ m ∈ Finset.Ioc n (n + k), m) : ℝ)

end w439130.w409989.w451509
