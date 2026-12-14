module
public import P.M18644

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace w920300.w047857.w082010
open w357961 w357961.w080701 w357961.w560388 w903466 v767560 w904492 w920300.w047857

def w029659 (r : ℕ) (ω c : ℕ → ℝ → ℝ≥0) : w228079 r := fun i j => (r - (i : ℕ)) • ω j + c j

def bound (p r : ℕ) [Fact p.Prime] (N : Finset (OnePoint (ZMod p))) (ω c : OnePoint (ZMod p) → ℕ → ℝ → ℝ≥0)
    (j : ℕ) : ℝ :=
  ∫ μ in v383305 p, ∑ i : Fin (r + 1), ((w883580.Cone.w975879 N ω j μ : ℝ) * w687699 r i +
    ∑ v ∈ N, ((c v j μ : ℝ) + r * (ω v j μ : ℝ) / 2)) ^ 2 ∂w099946 p

def w073573 (r : ℕ) (U : Set ℝ) (δ σ : ℝ≥0) : w228079 r :=
  fun i => w883580.Cone.w398937 1 ((δ * ((r - (i : ℕ) : ℕ) : ℝ≥0) + (σ - δ * (r : ℝ≥0) / 2)) • w868153 U)

end w920300.w047857.w082010
