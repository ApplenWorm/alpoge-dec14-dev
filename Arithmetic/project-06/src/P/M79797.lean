import P.M19703

open scoped BigOperators
noncomputable section
namespace w439130.w906888.v602443.w237942
open w439130.w906888

namespace w897541

theorem w628857 (H R : ℕ) (hR : 1 ≤ R) : 0 ≤ Real.log (2 * (H : ℝ) * R) := by
  rcases Nat.eq_zero_or_pos H with h0 | hpos
  · simp [h0]
  · apply Real.log_nonneg
    have hH : (1 : ℝ) ≤ H := by exact_mod_cast hpos
    have hR' : (1 : ℝ) ≤ R := by exact_mod_cast hR
    nlinarith

end w897541

theorem w576162 (w868153 : w514021.w359073) : w897541 := by
  intro A k E e he hR
  have h := w868153 A E e ∅ hR he
  rw [Finset.sum_empty] at h
  have hL := w897541.w628857 E.H E.w492462 hR
  have hsq : 0 ≤ (E.w492462 : ℝ) ^ 2 := sq_nonneg _
  nlinarith [mul_nonneg hsq hL]

end w439130.w906888.v602443.w237942
