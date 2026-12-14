import P.M38138
import P.M16581

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace w439130.G
open w357961 w357961.w075803

section Weights
variable {ι : Type} [DecidableEq ι] {dep : ι → ℕ} {n : ℕ}

theorem w838611 (hd : ∀ l, dep l ≤ n) (β : w036615 dep) : w036615.v879376 β < n := lt_of_lt_of_le β.2 (hd _)

end Weights

end w439130.G
