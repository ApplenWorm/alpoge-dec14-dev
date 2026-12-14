module
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section

noncomputable section
namespace w439130.w979832

variable {d : ℕ}

def w248526 (x : Fin d → ℤ) : ℤ := x ⬝ᵥ x

def w013086 (x : Fin d → ℤ) : ℤ := Finset.univ.gcd x

def w008284 (x : Fin d → ℤ) : Fin d → ℤ := fun i => x i / w013086 x

def w141157 (d n : ℕ) : Finset (Fin d → ℤ) :=
  (Fintype.piFinset fun _ => Finset.Icc (-(n : ℤ)) n).filter fun x => w248526 x = n

def w271733 (d n : ℕ) (a : (Fin d → ℤ) → ℂ) : ℝ := ∑ x ∈ w141157 d n, ‖a x‖ ^ 2

open Classical in
def w876987 (d n : ℕ) (R : (Fin d → ℤ) → (Fin d → ℤ) → (Fin d → ℤ) → (Fin d → ℤ) → Prop)
    (a : (Fin d → ℤ) → ℂ) : ℝ :=
  ∑ x₁ ∈ w141157 d n, ∑ x₂ ∈ w141157 d n, ∑ x₃ ∈ w141157 d n, ∑ x₄ ∈ w141157 d n,
    if R x₁ x₂ x₃ x₄ then ‖a x₁‖ * ‖a x₂‖ * ‖a x₃‖ * ‖a x₄‖ else 0

def w075430 (d n : ℕ) (a : (Fin d → ℤ) → ℂ) : ℝ := w876987 d n (fun x₁ x₂ x₃ x₄ => x₁ + x₂ = x₃ + x₄) a

def w262071 (u v w : Fin d → ℤ) : Prop :=
  u ≠ 0 ∧ v ≠ 0 ∧ w ≠ 0 ∧ w248526 (w008284 v) ≤ w248526 (w008284 u) ∧
    w248526 (w008284 w) ≤ w248526 (w008284 u)

end w439130.w979832
