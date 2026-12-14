module

public import P.M99009
public import P.M07851

@[expose] public section

noncomputable section

namespace w357961.w080701

variable {p : ℕ} [Fact p.Prime] [NeZero p]

theorem w682168 (p : ℕ) [Fact p.Prime] :
    ∃ α : AlgebraicClosure (ZMod p), α ≠ 0 ∧ α ≠ 1 := by
  classical exact (Infinite.exists_notMem_finset {0, 1}).imp fun _ _ => by simp_all
end w357961.w080701
