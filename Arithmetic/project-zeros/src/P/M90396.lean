module

public import P.M31606

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace w920300.v468098.v426013

open w883580 w920300.w771498 w920300.v468098.w784141

def w558871 (β₀ : ℝ) : ℝ := min (β₀ / 3) (1 / 500)

def w809580 (β : ℝ) (r h₀ : ℕ) : ℕ := (w021946 β r + 1) * 2 ^ h₀

def w404753 (β : ℝ) (r h₀ : ℕ) : Fin (w809580 β r h₀) ≃ Fin (w021946 β r + 1) × Fin (2 ^ h₀) :=
  finProdFinEquiv.symm

def w137773 (η β : ℝ) (r h₀ : ℕ) (t : Fin (w809580 β r h₀)) : ℤ → ℕ :=
  w881689 η β r h₀ (w404753 β r h₀ t)

def w493548 (η β : ℝ) : ℤ := ⌈Real.log (7 / 5 * (1 - β)) / η⌉

end w920300.v468098.v426013
