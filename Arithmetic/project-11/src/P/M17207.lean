import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace w403962.w300987

theorem w022039 (k m : ℕ) (C γ N : ℝ) (hk : 1 ≤ k) (w815056 : k ≤ m)
    (hmN : 1 ≤ m * N) (w819175 : 0 ≤ C) (hC : C ≤ k * k) (w528902 : 0 ≤ γ) (w369475 : γ ≤ k) :
    14 * (m : ℝ) * ((35 * m ^ 3 : ℕ) : ℝ) * (1 / (1200 * (m : ℝ) ^ 6)) / N +
      (|C - γ| + 2 * C) * (2 * (((35 * m ^ 3 : ℕ) : ℝ) * (1 / (1200 * (m : ℝ) ^ 6)))) ≤
      1 / (m : ℝ) := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hkm' : (k : ℝ) ≤ m := by exact_mod_cast w815056
  have hm : 0 < (m : ℝ) := by linarith
  have hN : 0 < N := pos_of_mul_pos_right (one_pos.trans_le hmN) hm.le
  have hX : |C - γ| + 2 * C ≤ 4 * (m : ℝ) ^ 2 := by
    have := abs_sub_le_iff.2 (⟨by linarith, by linarith⟩ : C - γ ≤ C + γ ∧ γ - C ≤ C + γ)
    nlinarith
  have e : 14 * (m : ℝ) * ((35 * m ^ 3 : ℕ) : ℝ) * (1 / (1200 * (m : ℝ) ^ 6)) / N +
      (|C - γ| + 2 * C) * (2 * (((35 * m ^ 3 : ℕ) : ℝ) * (1 / (1200 * (m : ℝ) ^ 6)))) =
      (49 / (m * N) + 7 * ((|C - γ| + 2 * C) / m ^ 2)) / (120 * m) := by
    push_cast; field_simp; ring
  rw [e, div_le_div_iff₀ (by positivity) hm, one_mul]
  have h1 : 49 / (m * N) ≤ 49 := div_le_self (by norm_num) hmN
  have h2 : (|C - γ| + 2 * C) / m ^ 2 ≤ 4 := (div_le_iff₀ (by positivity)).2 hX
  nlinarith

end w403962.w300987
