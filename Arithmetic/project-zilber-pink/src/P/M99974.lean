module

public import P.M07941
public import P.M01728
public import P.M47825
public import P.M58427

@[expose] public section

namespace w883580

open Real MeasureTheory Filter Topology

open Set

variable {h R : ℂ → ℂ}

theorem w849211 {σ : ℝ} (hσ : -1 / 2 < σ) :
    riemannZeta ((σ : ℂ) + 1) ≠ 0 := by
  rcases le_or_gt 0 σ with h0 | h0
  · exact riemannZeta_ne_zero_of_one_le_re (by simp; linarith)
  · have hc : (σ : ℂ) + 1 = ((σ + 1 : ℝ) : ℂ) := by push_cast; ring
    rw [hc]
    exact w867986 (by linarith) (by                  linarith)

end w883580
