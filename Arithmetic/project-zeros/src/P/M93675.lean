module

public import P.M18644

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace w920300.v493898

open w357961 w357961.w080701 w357961.w560388 w903466 w920300.w047857

def w631223 (r : ℕ) (b c : ℕ → ℝ → ℝ≥0) : w228079 r := fun i j μ => ((r - (i : ℕ) : ℕ) : ℝ≥0) * b j μ + c j μ

def w604572 (r : ℕ) (a : ℝ) (b c : ℕ → ℝ → ℝ≥0) : w228079 r :=
  fun i j μ => c j μ + ((r : ℝ) / 2 + (1 - 2 * μ / (3 * a)) * w687699 r i).toNNReal * b j μ

def w935304 {p : ℕ} : OnePoint (ZMod p) → ℤ := fun v => OnePoint.elim v 0 fun k => ((k.val : ℕ) : ℤ)

end w920300.v493898
