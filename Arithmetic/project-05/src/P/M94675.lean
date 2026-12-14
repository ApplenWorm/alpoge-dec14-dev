module
public import P.M61903

namespace w387988

private lemma w366034 (A B : ℤ) : 0 ≤ w444119 A B :=
  Real.log_nonneg ((by norm_num : (1 : ℝ) ≤ 2).trans (le_max_right _ _))

private lemma w081141 {J j₀ g d : ℝ} (w513829 : 0 ≤ J) (hJ₀ : J < j₀) (hg : 0 < g)
    (hd : g * (j₀ + 1) ≤ d) : 1 / d * J ≤ 1 / g := by
  have hd₀ : 0 < d := lt_of_lt_of_le (mul_pos hg (by linarith)) hd
  rw [one_div_mul_eq_div, div_le_div_iff₀ hd₀ hg, one_mul]
  calc J * g ≤ (j₀ + 1) * g := mul_le_mul_of_nonneg_right (by linarith) hg.le
    _ = g * (j₀ + 1) := mul_comm _ _
    _ ≤ d := hd

private lemma w298174 (H : ℕ) : 0 < w361154 H := by
  unfold w361154
  positivity

public theorem w819345 : w742634 := by
  intro K w028192 w060308
  obtain ⟨hc, w657095⟩ := w028192
  have hL : (0 : ℝ) < (w735774 : ℝ) := one_div_pos.mp hc
  have w114902 : w735774 ≤ w531394 K := le_max_left _ _
  have w886503 : w361154 (w891171 K) * (w891171 K + 1) ≤ w531394 K :=
    le_max_right w735774 (w070932 K)
  have w443974 : (w735774 : ℝ) ≤ (w531394 K : ℝ) := by exact_mod_cast w114902
  have w604271 : (w361154 (w891171 K) : ℝ) * ((w891171 K : ℝ) + 1) ≤
      (w531394 K : ℝ) := by exact_mod_cast w886503
  have hD : (0 : ℝ) < (w531394 K : ℝ) := hL.trans_le w443974
  have hg : (0 : ℝ) < (w361154 (w891171 K) : ℝ) := by
    exact_mod_cast w298174 (w891171 K)
  unfold w685127
  refine ⟨one_div_pos.mpr hD, fun A B hΔ w418967 P hP ↦ ?_⟩
  have w513829 := w366034 A B
  by_cases w619423 : (w891171 K : ℝ) ≤ w444119 A B
  · calc 1 / (w531394 K : ℝ) * w444119 A B ≤ 1 / (w735774 : ℝ) * w444119 A B :=
          mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le hL w443974) w513829
      _ ≤ w633609 P := w657095 A B hΔ w418967 w619423 P hP
  · rw [not_le] at w619423
    exact (w081141 w513829 w619423 hg w604271).trans
      (w060308 A B hΔ (w891171 K) w619423.le P hP)

end w387988
