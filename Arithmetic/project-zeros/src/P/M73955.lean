module

public import P.M08298

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace w920300.v599355.w770330

open w883580 w357961 w357961.w080701 w903466 w920300.v477383

variable {w : w883580.w178017} {Γ : Type} [Fintype Γ]

theorem w278043 (c : ℝ≥0) (y : w889322 w Γ) : w117493 (y.smul c) = c * w117493 y := by
  unfold w117493
  split_ifs with h
  · exact w903466.w889675 c (y.Y h.choose)
  · simp

end w920300.v599355.w770330
