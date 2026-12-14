module
public import P.M38405

@[expose] public section

noncomputable section

namespace w439130.w611278.Dual.w965863

open Module Polynomial
open scoped NNReal

def w112822 : Prop := w539432 fun E F _ _ _ _ _ _ => ∀ (s : w267866) (v : Valuation F ℝ≥0) (p : ℕ) (y : F)
  (β : ℕ → w687479) (u : E), 0 < p → w399005 s (v.comap (algebraMap E F)) →
  y ^ p + ∑ j ∈ Finset.range p, algebraMap w687479 F (β j) * y ^ j = algebraMap E F u →
  (∀ x : F, ∃ a : Fin p → E, x = ∑ j, algebraMap E F (a j) * y ^ (j : ℕ)) →
  (∀ a : Fin p → E, v (∑ j, algebraMap E F (a j) * y ^ (j : ℕ)) =
    Finset.univ.sup fun j => v (algebraMap E F (a j))) →
  w399005 s v

def w880081 : Prop := w539432 fun E F _ _ _ _ _ _ => ∀ (v : Valuation F ℝ≥0) (g p : ℕ) (T : Fin g → E)
  (i : Fin g) (y : F) (β : ℕ → w687479), w135282 → FiniteDimensional E F →
  w012146 (v.comap (algebraMap E F)) T → v y ≤ 1 → (∀ j < p, v (algebraMap w687479 F (β j)) ≤ 1) →
  y ^ p + ∑ j ∈ Finset.range p, algebraMap w687479 F (β j) * y ^ j = algebraMap E F (T i) →
  (∀ x : F, v x ≤ 1 → ∃ a : Fin p → E, x = ∑ j, algebraMap E F (a j) * y ^ (j : ℕ) ∧
    ∀ j, v (algebraMap E F (a j)) ≤ 1) →
  w012146 v (Function.update (algebraMap E F ∘ T) i y)

end w439130.w611278.Dual.w965863
