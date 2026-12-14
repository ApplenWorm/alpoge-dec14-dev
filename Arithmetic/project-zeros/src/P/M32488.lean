module
public import P.M98280
public import P.M07945
public import P.M19487

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v468098.w210008

open w883580 w357961 w357961.w080701 w357961.w560388 w903466 w920300.w047857 w920300.v468098 w920300.v493898

theorem w438288 {h η β : ℝ} {r : ℕ} {Φ : Type} (hr : 1 ≤ r) (w914655 : Φ × Fin (r + 1) → w189047)
    (α : Φ × Fin (r + 1)) :
    (Real.toNNReal (w841399 h * w288658 β r) * (w288658 β r : ℝ≥0)⁻¹) •
        v173046.w040076 (2 * r : ℝ≥0) (w438565.w327204 h η β r w914655) α =
      Real.toNNReal (w841399 h) • w631223 (w021946 β r) ((w914655 α).w321324 h η) (w189047.w321324 (fun j k => (r : ℝ≥0) * w914655 α j k) h η) := by
  have hρ : (w288658 β r : ℝ≥0) ≠ 0 := by
    have : 1 ≤ w288658 β r := by unfold w288658; omega
    exact_mod_cast (show w288658 β r ≠ 0 by omega)
  have hc : Real.toNNReal (w841399 h * w288658 β r) * (w288658 β r : ℝ≥0)⁻¹ = Real.toNNReal (w841399 h) := by
    rw [mul_comm (w841399 h), Real.toNNReal_mul (by positivity), Real.toNNReal_natCast, mul_comm, ← mul_assoc,
      inv_mul_cancel₀ hρ, one_mul]
  rw [hc]
  congr 1
  funext l j μ
  have hr0 : (0 : ℝ≥0) < r := by exact_mod_cast hr
  have hpos : (((w021946 β r - (l : ℕ) : ℕ) : ℝ≥0) + 2 * r) ≠ 0 :=
    (add_pos_of_nonneg_of_pos (by positivity) (by positivity)).ne'
  have hle : (l : ℕ) ≤ w021946 β r := Nat.lt_succ_iff.mp l.isLt
  simp only [v173046.w040076, w438565.w327204, w438565.w279231, w189047.w321324, v493898.w631223, Pi.smul_apply, smul_eq_mul]
  split_ifs
  · rw [show ((w021946 β r - (l : ℕ) + r : ℕ) : ℝ≥0) = ((w021946 β r - (l : ℕ) : ℕ) : ℝ≥0) + r by push_cast; ring]
    field_simp
  · simp

end w920300.v468098.w210008
