module

public import P.M47935

@[expose] public section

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

def w105562 : Prop := ∀ (A : v746865) (P : Nat.Primes) (y : A.M.F) (w : (A.res P).M.F) (v : ℝ≥0) (e r b : ℝ), 0 < v → 0 < r →
  w.v008408 = ProbabilityTheory.gaussianReal 0 v → dist (A.w420401 P y) w ≤ e →
  v560712 (A.red P (y.step b)) (w.step b) ≤ 2 * (e / r) ^ 2 + 2 * r / Real.sqrt (2 * Real.pi * v)

def w176785 : Prop := ∀ (m : ℕ) (δ : Nat.Primes → ℝ), 2 ≤ m →
  ∑ ℓ ∈ v928440 m, Real.log ℓ * δ ℓ ≤
    Real.log m * Real.sqrt ((∑ ℓ ∈ v928440 m, Real.log ℓ / m.factorization ℓ * δ ℓ ^ 2) / Real.log m)

def w661683 : Prop := ∀ (A : v746865) (m : ℕ) (w w' : A.M.F), (Set.range w.step).Finite → (Set.range w'.step).Finite →
  ∀ (a φ : ℝ), 0 ≤ φ → w862484 A m φ (w.w219048.step a) (w'.w219048.step (a - φ)) ≤ ∑ ℓ ∈ v928440 m, Real.log ℓ *
    dist ((A.pl ℓ).v885041 ((m.factorization ℓ : ℝ≥0) • w)) ((A.pl ℓ).v885041 ((m.factorization ℓ : ℝ≥0) • w'))

def v000035 : Prop := ∀ (A : v746865) (m : ℕ) (w w' : A.M.F), 2 ≤ m → (Set.range w.step).Finite → (Set.range w'.step).Finite →
  ∀ (a φ : ℝ), 0 ≤ φ → w862484 A m φ (w.w219048.step a) (w'.w219048.step (a - φ)) ≤ Real.log m * Real.sqrt
    ((∑ ℓ ∈ v928440 m, Real.log ℓ / m.factorization ℓ *
      dist ((A.pl ℓ).v885041 ((m.factorization ℓ : ℝ≥0) • w)) ((A.pl ℓ).v885041 ((m.factorization ℓ : ℝ≥0) • w')) ^ 2) / Real.log m)

def v855993 : Prop := ∀ (A : v746865) (y : A.M.F) (a : ℤ) (k : ℕ), A.w152852 y →
  A.w152852 (w875043.w783368 (a : ℝ) (k : ℝ≥0) y) ∧ A.w152852 (w875043.w766314 (a : ℝ) (k : ℝ≥0) y)

def w260169 : Prop := ∀ (A : v746865) (d : v622112 A) (y : A.M.F) (ρ : ℕ) (a : ℤ) (k : ℕ), w904492.w327685 y ρ →
  d.D (w875043.w766314 (a : ℝ) (k : ℝ≥0) y) + d.D (w875043.w783368 (a : ℝ) (k : ℝ≥0) y) = d.D y

def w817237 : Prop := ∀ (A : v746865) (d : v622112 A) (y : A.M.F) (ρ : ℕ) (a : ℤ) (k : ℕ), A.w152852 y → w904492.w327685 y ρ → 0 < k →
  ∃ j : ℤ, a < j ∧ j ≤ a + k ∧ (k : ℝ) * -d.deg (y.step j) ≤ d.D (w875043.w783368 (a : ℝ) (k : ℝ≥0) y)

end w439130.E.w175802

namespace w439130.E.w175802

def w775530 : Prop := w774279 → w352017
def w481962 : Prop := w167885 → w774279 → w352017 → v773960
def w831676 : Prop := w588463 → w678882
def w865742 : Prop := v512523 → w211167 → w645653
def w981673 : Prop := w645653 → w105562
def w400786 : Prop := w176785 → w661683 → v000035

end w439130.E.w175802

