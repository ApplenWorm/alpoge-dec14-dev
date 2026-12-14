module

public import P.M85243
public import P.M10520
public import P.M38826
public import P.M47972

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.w648824

open w883580 w357961 w357961.w080701 w903466

variable {w : w883580.w178017}

def w817216 (n : ℕ) (a b : ℕ → ℝ → ℝ≥0) : ℝ :=
  w081091 n a a + w081091 n b b - 2 * w081091 n a b

def w549808 (Q Q' : ℕ) (x : ZMod Q) (d : ZMod Q') : ZMod Q :=
  x + ((d.val : ℕ) : ZMod Q)

def w841544 (sc : w816080) : Prop :=
  (10 : ℝ) ^ 5000 ≤ sc.T ∧ sc.n * Real.log sc.Y ≤ sc.T ^ (1 / 1000 : ℝ) ∧ sc.e ≤ sc.T ^ (-20 : ℝ)

def v670591 (sc : w816080) (k : ℕ) : ℝ := sc.T ^ (-((1 / 3 : ℝ) ^ k))

def w729643 (sc : w816080) : ℝ := v670591 sc 3

structure w464626 {sc : w816080} {q : ℕ} [NeZero q] {a : ℕ → ℝ → ℝ≥0} (ζ : w551197 w sc q a) : Prop where
  w803044 : ∀ X : w131897 → ZMod q, w369767 X → |w225675 (ζ.Y X) ^ 2 - w081091 sc.n a a| ≤ 1 / sc.T
  w489817 : ∀ X : w131897 → ZMod q, w369767 X →
    |w530770 (ζ.Y X) (w851296 w.A.tow058570 X) - w604244 sc.n a| ≤ 1 / sc.T
  approx : ∀ X : w131897 → ZMod q, w369767 X → w.v090508 (ζ.Y X) sc.G sc.G (1 / sc.T)

def v730478 (w : w883580.w178017) (sc : w816080) (a : ℕ → ℝ → ℝ≥0) (q' : ℕ) [NeZero q'] : Prop :=
  ∀ (Q : ℕ) [NeZero Q], (q' : ℝ) * sc.T ^ 4 ≤ Q → Real.log Q ≤ sc.T ^ (1 / 1000 : ℝ) → ∀ J : w.w514595 sc Q a,
    ∀ (B : w131897 → ZMod Q) (X : w131897 → ZMod q'), w369767 (fun o => (B o, X o)) →
      w530770 (J.Y (v156606 B (w136914 X))) (w851296 w.A.tow058570 B) ≤ (sc.T ^ 3)⁻¹

end w920300.w648824
