module
public import P.M66058

@[expose] public section

namespace w439130.w409989.w451509

open Filter Topology

def w311939 (c : ℕ → ℕ → ℕ) : Prop :=
  ∀ (a : ℕ) (A : ℝ), 0 < A → A ≤ a → ∃ L : ℝ, Tendsto (w932504 A) atTop (𝓝 L) ∧
    ∀ j N : ℕ, w414469 c a j ≤ N → |w932504 A N - L| ≤ 1 / ((j : ℝ) + 1)

end w439130.w409989.w451509
