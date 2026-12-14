module
public import P.M02563

@[expose] public section

noncomputable section
namespace w439130.w966260.w930355
open w439130.w966260.Core NumberField IsDedekindDomain

variable {L : Type} [Field L] [NumberField L]

private theorem w866897 (w : w682678 L) (q : ℕ) (y : L) :
    w628036 w q y = -((WithZero.log (w.valuation L y) : ℤ) : ℝ) / (v121985 w (q : L) : ℝ) := by
  simp [w628036, v121985]

private theorem w236126 {w : w682678 L} {q : ℕ} (hw : Over w q) : (0 : ℝ) < v121985 w (q : L) := by
  have w190203 : (q : L) ≠ 0 := Nat.cast_ne_zero.mpr hw.1.ne_zero
  have hlt : w.valuation L (q : L) < 1 := by
    rw [← map_natCast (algebraMap (𝓞 L) L) q, HeightOneSpectrum.valuation_lt_one_iff_mem]
    exact hw.2
  have h0 : w.valuation L (q : L) ≠ 0 := (Valuation.ne_zero_iff _).mpr w190203
  have h := (WithZero.log_lt_log h0 one_ne_zero).2 hlt
  rw [WithZero.log_one] at h
  have : (0 : ℤ) < v121985 w (q : L) := by
    unfold v121985
    omega
  exact_mod_cast this

private theorem w927483 (w : w682678 L) (q : ℕ) {y : L} (h : w.valuation L y = 1) :
    w628036 w q y = 0 := by
  rw [w866897, h, WithZero.log_one]
  simp

private theorem w455651 {w : w682678 L} {q : ℕ} (hw : Over w q) {y : L} (hy : y ≠ 0)
    (h : w.valuation L y < 1) : 0 < w628036 w q y := by
  have h0 : w.valuation L y ≠ 0 := (Valuation.ne_zero_iff _).mpr hy
  have hl := (WithZero.log_lt_log h0 one_ne_zero).2 h
  rw [WithZero.log_one] at hl
  rw [w866897]
  have : (0 : ℝ) < -((WithZero.log (w.valuation L y) : ℤ) : ℝ) := by
    have : ((WithZero.log (w.valuation L y) : ℤ) : ℝ) < 0 := by exact_mod_cast hl
    linarith
  exact div_pos this (w236126 hw)

private theorem w740719 {w : w682678 L} {q : ℕ} (hw : Over w q) {y : L}
    (h : 1 < w.valuation L y) : w628036 w q y < 0 := by
  have h0 : w.valuation L y ≠ 0 := ne_of_gt (lt_trans zero_lt_one h)
  have hl := (WithZero.log_lt_log one_ne_zero h0).2 h
  rw [WithZero.log_one] at hl
  rw [w866897]
  have : -((WithZero.log (w.valuation L y) : ℤ) : ℝ) < 0 := by
    have : (0 : ℝ) < ((WithZero.log (w.valuation L y) : ℤ) : ℝ) := by exact_mod_cast hl
    linarith
  exact div_neg_of_neg_of_pos this (w236126 hw)

private theorem w044353 (w : w682678 L) (q : ℕ) (y : L) : w628036 w q y⁻¹ = -w628036 w q y := by
  rw [w866897, w866897, map_inv₀, WithZero.log_inv]
  push_cast
  ring

private theorem w336218 (w : w682678 L) (q : ℕ) (y : L) : w628036 w q (-(y ^ 2)⁻¹) = -2 * w628036 w q y := by
  rw [w866897, w866897, Valuation.map_neg, map_inv₀, map_pow, WithZero.log_inv, WithZero.log_pow]
  simp only [nsmul_eq_mul, Int.cast_neg, Int.cast_mul, Int.cast_natCast]
  push_cast
  ring

theorem w426932 : w279785 := by
  intro L _ _ w q y hy0 hy1 hw
  have w443835 : (1 : L) - y ≠ 0 := sub_ne_zero.2 (Ne.symm hy1)
  have w601030 : w628036 w q 1 = 0 := w927483 w q (map_one _)
  have w632973 : w628036 w q (-1) = 0 := w927483 w q (by rw [Valuation.map_neg, map_one])
  rcases lt_trichotomy (w.valuation L y) 1 with h | h | h
  ·
    have hv1 : w.valuation L (1 - y) = 1 := Valuation.map_one_sub_of_lt _ h
    have hpos := w455651 hw hy0 h
    have h1 := w927483 w q hv1
    refine ⟨0, by simpa [w228258] using h.le, ?_, fun hu => absurd hu.1 h.ne⟩
    simp only [w173320, w228258, w172581, Matrix.cons_val_zero, h1, w601030]
    simp only [max_def]
    split_ifs <;> linarith
  ·
    have hle : w.valuation L (1 - y) ≤ 1 := Valuation.map_sub_le _ (map_one _).le h.le
    have h0 := w927483 w q h
    rcases hle.lt_or_eq with h' | h'
    · have hpos := w455651 hw w443835 h'
      refine ⟨1, by simpa [w228258] using h'.le, ?_, fun hu => absurd hu.2 h'.ne⟩
      simp only [w173320, w228258, w172581, Matrix.cons_val_one, Matrix.cons_val_zero, h0, w632973]
      simp only [max_def]
      split_ifs <;> linarith
    · have h1 := w927483 w q h'
      refine ⟨0, by simpa [w228258] using h.le, ?_, fun _ => by simpa [w228258] using h0⟩
      simp only [w173320, w228258, w172581, Matrix.cons_val_zero, h0, h1, w601030]
      simp only [max_def]
      split_ifs <;> linarith
  ·
    have hv1 : w.valuation L (1 - y) = w.valuation L y := by
      rw [Valuation.map_sub_eq_of_lt_right _ (by rwa [map_one])]
    have hneg := w740719 hw h
    have w444464 := w740719 hw (hv1 ▸ h)
    refine ⟨2, ?_, ?_, fun hu => absurd hu.1 h.ne'⟩
    · change w.valuation L y⁻¹ ≤ 1
      rw [map_inv₀]
      exact (inv_lt_one_of_one_lt₀ h).le
    · change w173320 (w628036 w q) y = w628036 w q y⁻¹ - w628036 w q (-(y ^ 2)⁻¹)
      rw [w044353, w336218, w173320]
      have w573381 := w866897 w q (1 - y)
      rw [hv1, ← w866897] at w573381
      rw [w573381]
      simp only [max_def]
      split_ifs <;> linarith

end w439130.w966260.w930355
