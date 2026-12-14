import P.M17587
import P.M07202

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace w439130.G
open w357961 w357961.w075803
open w357961.w560388.w646996 (w094882 w627428 w104817 w387061
  w557871
  w181798 w815426)

variable {ι : Type} [Fintype ι] [DecidableEq ι] (dep : ι → ℕ)

def w489906 (R : w913560) (τ : ι → ℝ≥0) : w536022 dep → ℕ → ℝ
  | (β, false) => fun i => τ (w036615.v153197 β) * R.J i
  | (_, true) => R.w195082

variable {dep} {R : w913560} {τ : ι → ℝ≥0} {Z : w536022 dep → w453644} {y : ι → v998482}

variable {a b c : ℕ → ℕ} (W : w370565 R a b c)

variable {W} (hn : 0 < R.n) (hd : ∀ l, dep l ≤ R.n) (hτ : ∀ l, 0 < τ l ∧ τ l < 2)
  (h : R.v490046 Z (w489906 dep R τ))
  (hy : v732368 R τ y)
include hn hd hτ h

end w439130.G
