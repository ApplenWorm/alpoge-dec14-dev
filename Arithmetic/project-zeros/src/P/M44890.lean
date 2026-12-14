module

public import P.M65327

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace w920300.v468098.v811615

open w920300.w502244

variable {σ : Type}

def w394737 (P : σ → w189047) : σ ⊕ σ → w189047 :=
  Sum.elim (w773381 2 (w391350 (1 / 2) P)) (w773381 2 (w161837 (1 / 2) P))

def w356284 (h₀ : ℕ) (P : σ → w189047) : σ × Fin (2 ^ h₀) → w189047 := fun x j k =>
  min 1 ((2 : ℝ≥0) ^ h₀ * P x.1 j k - (x.2 : ℕ))

def w079898 (h₀ : ℕ) (P : σ → w189047) : σ × Fin (2 ^ h₀) → w189047 := fun x j k =>
  if ((x.2 : ℕ) : ℝ≥0) + 1 ≤ (2 : ℝ≥0) ^ h₀ * P x.1 j k then 1 else 0

end w920300.v468098.v811615
