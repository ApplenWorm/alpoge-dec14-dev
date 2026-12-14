module
public import P.M61427

@[expose] public section

open w387988 w351061 Matrix Real Module

namespace w461327

def w744183 : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [NumberField K] (ι : K →+* ℂ) (P : w196953) (φ : w892617 p)
  (j : K), 37 ≤ p → ι j = w949631 P.τ → w386868 ι P.τ φ → w106374 p P.τ → finrank ℚ K ≤ p →
  (∀ σ : ℂ ≃+* ℂ, (∀ x, σ (ι x) = ι x) ↔ w847327 σ P.τ φ ∧ σ P.c₄ = P.c₄ ∧ σ P.c₆ = P.c₆) →
  w909225 K ≤ 10 ^ 50 * (finrank ℚ K / w794211 φ + exp (2 * (1 + log p) ^ (3 / 4 : ℝ)) / p ^ (1 / 80 : ℝ)) *
    (ht j + log p ^ 3 + w455305 p j) + 10 * log p ^ 2 * (1 + w455305 p j)

end w461327
