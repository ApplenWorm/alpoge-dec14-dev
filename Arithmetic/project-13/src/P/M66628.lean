import Mathlib

section

noncomputable section
namespace w439130.v447140.v804606
open NumberField

variable {K : Type} [Field K] [NumberField K] {n : ℕ}

def w467041 (w : InfinitePlace K) (x : Fin n → K) : ℝ := ⨆ i : Fin n, w (x i)

def w369295 (v : FinitePlace K) (x : Fin n → K) : ℝ := ⨆ i : Fin n, v (x i)

def w126728 (x : Fin n → K) : ℝ :=
  (∏ w : InfinitePlace K, w467041 w x ^ w.mult) * ∏ᶠ v : FinitePlace K, w369295 v x

def v818239 (x : Fin n → K) : ℝ := Real.log (w126728 x) / (Module.finrank ℚ K : ℝ)

def w819823 (l : Fin n → K) : ℝ := v818239 (Fin.cons 1 l : Fin (n + 1) → K)

def w224273 {R : ℕ} (L : Fin R → Fin n → K) : ℝ := ⨆ r : Fin R, w819823 (L r)

def w285502 (T : Finset (FinitePlace K)) : ℝ :=
  ∏ v ∈ T, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ)

def v674267 {R : ℕ} (L : Fin R → Fin n → K) (T : Finset (FinitePlace K)) : ℝ :=
  1 + w224273 L + Real.log |(discr K : ℝ)| + Real.log (w285502 T)

end w439130.v447140.v804606
