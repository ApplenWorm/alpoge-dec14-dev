module

public import P.M68732

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300

open w883580 w357961 w357961.w080701 w903466

variable (w : w883580.w178017)

structure w551197 (sc : w816080) (q : ℕ) [NeZero q] (a : ℕ → ℝ → ℝ≥0) extends w889322 w (ZMod q) where
  cell : ∀ (Q : ℕ) [NeZero Q], (q : ℝ) * sc.T ^ 10 ≤ Q → Real.log Q ≤ sc.T / 2 → ∀ J : w.w514595 sc Q a,
    ∀ (B : w131897 → ZMod Q) (X : w131897 → ZMod q), w369767 (fun o => (B o, X o)) →
      dist (J.Y (v156606 B (w136914 X)) ⊞₂ w851296 w.A.tow058570 B) (Y X ⊞₂ w851296 w.A.tow058570 B) ≤ 1 / sc.T

end w920300
