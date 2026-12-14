module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Data.NNReal.Basic
public import Mathlib.Algebra.Order.Floor.Ring

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace w920300

abbrev w189047 : Type := ℕ → ℤ → ℝ≥0

namespace w189047

def w321324 (P : w189047) (h η : ℝ) : ℕ → ℝ → ℝ≥0 := fun j μ =>
  if 0 < μ then P j (⌈Real.log (μ / h) / η⌉ - 1) else 0

def v364617 (P : w189047) (m : ℕ) (k₀ k₁ : ℤ) : Prop :=
  (∀ k, Antitone fun j => P j k) ∧ (∀ j k, P j k ≤ 1) ∧ (∀ j k, m ≤ j → P j k = 0) ∧
    ∀ j k, P j k ≠ 0 → k₀ ≤ k ∧ k < k₁

def wt (P : w189047) (η : ℝ) (m : ℕ) (k₀ k₁ : ℤ) : ℝ :=
  ∑ j ∈ Finset.range m, ∑ k ∈ Finset.Ico k₀ k₁,
    (P j k : ℝ) * (Real.exp ((k + 1) * η) - Real.exp (k * η))

def w225257 (f : ℤ → ℕ) : w189047 := fun j k => if j < f k then 1 else 0

open Classical in
def v538031 (P : w189047) (m : ℕ) (θ : ℝ≥0) (k : ℤ) : ℕ :=
  ((Finset.range m).filter fun j => θ < P j k).card

def w175802 (P : w189047) (ν : ℝ) : Prop :=
  ∀ j k, 0 < P (j + 1) k → 1 / ν ≤ (P j k : ℝ) - P (j + 1) k

end w189047

end w920300
