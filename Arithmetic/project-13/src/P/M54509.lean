import P.M47935

section

open scoped NNReal BigOperators

noncomputable section

namespace w439130.E.w175802
open w357961 w357961.w075803 w357961.w560388 w903466 w919496
open w357961.w075803.v232698 (v928440)

def v512523 : Prop := ∀ (d b b' : ℝ), 0 < d →
  |w228818 d b - w228818 d b'| ≤ |b - b'| / (d * Real.sqrt (2 * Real.pi))

def w211167 : Prop := ∀ (L : Type) [w694147 L] (y : w560912 L) (v : ℝ≥0), 0 < v →
  y.v008408 = ProbabilityTheory.gaussianReal 0 v → ∀ c : ℝ, val (y.step c) = w228818 (Real.sqrt v) c

def w645653 : Prop := ∀ (L : Type) [w694147 L] (x w : w560912 L) (v : ℝ≥0) (e r b : ℝ), 0 < v → 0 < r →
  w.v008408 = ProbabilityTheory.gaussianReal 0 v → dist x w ≤ e →
  v560712 (x.step b) (w.step b) ≤ 2 * (e / r) ^ 2 + 2 * r / Real.sqrt (2 * Real.pi * v)

def w105562 : Prop := ∀ (A : v746865) (P : Nat.Primes) (y : A.M.F) (w : (A.res P).M.F) (v : ℝ≥0)
    (e r b : ℝ), 0 < v → 0 < r →
  w.v008408 = ProbabilityTheory.gaussianReal 0 v → dist (A.w420401 P y) w ≤ e →
  v560712 (A.red P (y.step b)) (w.step b) ≤ 2 * (e / r) ^ 2 + 2 * r / Real.sqrt (2 * Real.pi * v)

end w439130.E.w175802

namespace w439130.E.w175802

def w775530 : Prop := w774279 → w352017
def w481962 : Prop := w167885 → w774279 → w352017 → v773960
def w831676 : Prop := w588463 → w678882
def w865742 : Prop := v512523 → w211167 → w645653
def w981673 : Prop := w645653 → w105562

end w439130.E.w175802
