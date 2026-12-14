import Mathlib

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w733392

open Polynomial WeierstrassCurve.Affine

noncomputable section

section w569116

variable {w131897 : Type*} [Field w131897] [CharZero w131897] [DecidableEq w131897]

def f (l : w131897) : w131897[X] := X * (X - 1) * (X - Polynomial.C l)

def v150566 (l : w131897) : w131897 := -(1 + l)

def w651222 (l : w131897) : WeierstrassCurve w131897 := { a₁ := 0, a₂ := v150566 l, a₃ := 0, a₄ := l, a₆ := 0 }

omit [CharZero w131897] [DecidableEq w131897] in
theorem w645305 {l : w131897} (hl : l ≠ 0) : (w651222 l).toAffine.Nonsingular 0 0 := by
  rw [nonsingular_iff']
  refine ⟨by simp [equation_iff, w651222], Or.inl ?_⟩
  simpa [w651222] using hl

def v994369 (l : w131897) (hl : l ≠ 0) : (w651222 l).toAffine.Point := .some 0 0 (w645305 hl)

def w972207 {W : WeierstrassCurve.Affine w131897} : W.Point → w131897
  | .zero => 0
  | .some x _ _ => x

variable (l : w131897) (C : AddSubgroup (w651222 l).toAffine.Point)

abbrev w571884 : Set (w651222 l).toAffine.Point := (C : Set (w651222 l).toAffine.Point) \ {0}

def v121985 : ℕ := Nat.card C

def w986635 : w131897 := ∑ᶠ T ∈ w571884 l C, w972207 T

def sf : w131897 := ∑ᶠ T ∈ w571884 l C, (f l).eval (w972207 T)

def w962158 : w131897[X] := ∏ᶠ T ∈ w571884 l C, (X - Polynomial.C (w972207 T))

def w053562 (z : RatFunc w131897) : RatFunc w131897 :=
  algebraMap w131897[X] (RatFunc w131897) (derivative z.num * z.denom - z.num * derivative z.denom) /
    (algebraMap w131897[X] (RatFunc w131897) z.denom) ^ 2

def w156585 : RatFunc w131897 :=
  algebraMap w131897[X] (RatFunc w131897) (derivative (w962158 l C)) /
    ((v121985 l C : RatFunc w131897) * algebraMap w131897[X] (RatFunc w131897) (w962158 l C))

def M (z : RatFunc w131897) : RatFunc w131897 :=
  algebraMap w131897[X] (RatFunc w131897) (derivative (f l)) * z +
    2 * algebraMap w131897[X] (RatFunc w131897) (f l) * w053562 z

def v379739 : w131897 := ∑ᶠ T ∈ w571884 l C, (derivative (f l)).eval (w972207 T)

def v405800 : w131897 :=
  ∑ᶠ T ∈ w571884 l C, (2 * (f l).eval (w972207 T) + w972207 T * (derivative (f l)).eval (w972207 T))

def g : w131897[X] :=
  X ^ 3 + Polynomial.C (v150566 l) * X ^ 2 + Polynomial.C (l - 5 * v379739 l C) * X +
    Polynomial.C (-4 * v150566 l * v379739 l C - 7 * v405800 l C)

def w552813 : w131897[X] :=
  (g l C).comp (Polynomial.C (v121985 l C : w131897) * X - Polynomial.C (v150566 l / 3)) *
    Polynomial.C (1 / (v121985 l C : w131897) ^ 3)

def Q : w131897 := (v150566 l ^ 2 - 3 * (l - 5 * v379739 l C)) / (9 * (v121985 l C : w131897) ^ 2)

def R : w131897 :=
  (2 * v150566 l ^ 3 / 27 - v150566 l * (l - 5 * v379739 l C) / 3 + (-4 * v150566 l * v379739 l C - 7 * v405800 l C)) /
    (2 * (v121985 l C : w131897) ^ 3)

def p : w131897 := (v150566 l / 3 - w986635 l C) / (v121985 l C : w131897)

def P : w131897 := p l C + l

def a : w131897 := 1 / (2 * l * (l - 1))

def w219778 : Fin 5 → w131897 := ![l, a l, P l C, Q l C, R l C]

theorem w965081 (hn : (v121985 l C : w131897) ≠ 0) :
    w552813 l C = X ^ 3 - Polynomial.C (3 * Q l C) * X + Polynomial.C (2 * R l C) := by
  have : Infinite w131897 := Infinite.of_injective Nat.cast Nat.cast_injective
  apply Polynomial.funext
  intro r
  simp only [w552813, g, Q, R, eval_mul, eval_comp, eval_add, eval_sub, eval_pow, eval_X, eval_C]
  field_simp
  ring

omit [CharZero w131897] [DecidableEq w131897] in
theorem w081220 (q : w131897[X]) :
    w053562 (algebraMap w131897[X] (RatFunc w131897) q) = algebraMap w131897[X] (RatFunc w131897) (derivative q) := by
  simp [w053562, RatFunc.num_algebraMap, RatFunc.denom_algebraMap]

end w569116

section Ring

open MvPolynomial

variable (k : Type*) [CommRing k]

abbrev w550267 : Type _ := MvPolynomial (Fin 5) k

abbrev Y : Type := w550267 ℤ

def w545725 : w550267 k := X 0
def w192082 : w550267 k := X 1
def w689860 : w550267 k := X 2
def w987438 : w550267 k := X 3
def w891027 : w550267 k := X 4

def e : Derivation k (w550267 k) (w550267 k) :=
  (w689860 k ^ 2 - w987438 k) • pderiv 2 + (4 * (w689860 k * w987438 k - w891027 k)) • pderiv 3 +
    (6 * (w689860 k * w891027 k - w987438 k ^ 2)) • pderiv 4

def h : Derivation k (w550267 k) (w550267 k) :=
  (2 * w689860 k) • pderiv 2 + (4 * w987438 k) • pderiv 3 + (6 * w891027 k) • pderiv 4

def w511031 : Derivation k (w550267 k) (w550267 k) := pderiv 2

def w234395 : w550267 k := w192082 k * w545725 k * (w545725 k - 1)

def D : Derivation k (w550267 k) (w550267 k) :=
  pderiv 0 - (2 * w192082 k ^ 2 * (2 * w545725 k - 1)) • pderiv 1 + w192082 k • e k + w234395 k • w511031 k

def w575353 : w550267 k := 2 * w545725 k * (w545725 k - 1) * w192082 k - 1

def v601280 : w550267 k := w987438 k ^ 3 - w891027 k ^ 2

def w767388 {F : Type*} [CommRing F] (y : Fin 5 → F) : Prop :=
  aeval y (w575353 ℤ) = 0 ∧ aeval y (v601280 ℤ) ≠ 0

theorem w394524 : D k (w545725 k) = 1 := by
  simp [D, e, w511031, w234395, w545725, w192082, w689860, w987438, w891027, pderiv_X]

theorem w730555 : D k (w192082 k) = -(2 * w192082 k ^ 2 * (2 * w545725 k - 1)) := by
  simp [D, e, w511031, w234395, w545725, w192082, w689860, w987438, w891027, pderiv_X]

theorem w598958 : D k (w689860 k) = w192082 k * (w689860 k ^ 2 - w987438 k) + w234395 k := by
  simp [D, e, w511031, w545725, w192082, w689860, w987438, w891027, pderiv_X]

theorem w496795 : D k (w987438 k) = w192082 k * (4 * (w689860 k * w987438 k - w891027 k)) := by
  simp [D, e, w511031, w234395, w545725, w192082, w689860, w987438, w891027, pderiv_X]

theorem w902677 : D k (w891027 k) = w192082 k * (6 * (w689860 k * w891027 k - w987438 k ^ 2)) := by
  simp [D, e, w511031, w234395, w545725, w192082, w689860, w987438, w891027, pderiv_X]

end Ring

end

end w733392
