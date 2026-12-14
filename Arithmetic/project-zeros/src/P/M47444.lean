module

public import P.M54562
public import P.M40518

@[expose] public section

noncomputable section
namespace w883580.v602443
open w357961 w357961.v746865

theorem w688138 (a b c : ℕ) : 0 ≤ Real.log ((a : ℝ) * b * c) := by
  have h : ((a : ℝ) * b * c) = ((a * b * c : ℕ) : ℝ) := by push_cast; ring
  rw [h]; exact Real.log_natCast_nonneg _

end w883580.v602443
