module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

noncomputable section

namespace w920300.v307400.w004381

theorem w422592 {k σ' Y w461455 w698149 NF o ε T M Θ c Pl hw w599178 Dg I I' r e₀ : ℝ}
    (hk : 1 ≤ k) (hσ : 1 ≤ σ') (hT : 100 ≤ T) (w116903 : 0 ≤ o) (w122121 : o ≤ 1) (w167010 : o * T ^ 10 ≤ ε)
    (w597482 : 0 ≤ Y) (w861811 : Y ≤ w461455) (w705319 : w461455 ≤ T) (w966046 : 0 ≤ w698149) (w029736 : w698149 ≤ T) {w854903 : ℝ} (w163873 : 0 ≤ w854903) (w540962 : w854903 ≤ w698149)
    (w869464 : M = 0 ∨ (1 ≤ M ∧ 1 ≤ Θ)) (w220158 : w461455 ≤ 2 * M * Θ) (w989790 : 0 ≤ Pl) (hPl : Pl ≤ M)
    (hc : 60 ≤ c) (hw0 : 0 ≤ hw)
    (w751453 : 0 ≤ NF) (hNF : NF ≤ k * (σ' * w698149 + σ' * o + 4)) (hr0 : 0 ≤ r) (hr : r ≤ o)
    (w848723 : 0 ≤ e₀) (he₀ : e₀ ≤ 11 * o)
    (hI' : k * σ' * w599178 - Dg - 2 * Pl - (k * ((σ' * o + 4) + σ' * o) * w461455 + o * (k * (σ' * (w854903 + o)))) -
        r * Y - ((NF + Y) * e₀ + e₀ ^ 2 / 2) ≤ I')
    (hI : I' - k * (3 * (σ' * o) + 10) * Y ≤ I) :
    k * σ' * w599178 - Dg - (c * Θ ^ 2 * (M * (hw + k)) / 2 + k * σ' * ε) ≤ I := by
  have w532320 : 0 ≤ k := by linarith
  have w732630 : 0 ≤ σ' := by linarith
  have w917643 : 0 ≤ w461455 := w597482.trans w861811
  have w293437 : 1 ≤ k * σ' := one_le_mul_of_one_le_of_one_le hk hσ
  have w619423 : 2 * Pl + 14 * (k * w461455) ≤ c * Θ ^ 2 * (M * (hw + k)) / 2 := by
    rcases w869464 with hM | ⟨hM, hΘ⟩
    · subst hM
      have hP : Pl = 0 := le_antisymm hPl w989790
      have hY : w461455 = 0 := le_antisymm (by simpa using w220158) w917643
      subst hP hY
      simp
    · have w646646 : 0 ≤ M := by linarith
      have w423507 : 0 ≤ Θ := by linarith
      have w155282 : Θ ≤ Θ ^ 2 := by nlinarith
      have w812362 : M ≤ M * Θ ^ 2 := le_mul_of_one_le_right w646646 (by nlinarith)
      have h1 : w461455 ≤ 2 * (M * Θ ^ 2) := by
        have : M * Θ ≤ M * Θ ^    2 := mul_le_mul_of_nonneg_left w155282 w646646
        linarith
      have h2 : k * w461455 ≤ k * (2 * (M * Θ ^ 2)) := mul_le_mul_of_nonneg_left h1 w532320
      have h3 : M * Θ ^ 2 ≤ k     * (M * Θ ^ 2) := le_mul_of_one_le_left (by positivity) hk
      have h4 : 30 * (k * (M *    Θ ^ 2)) ≤ c * (k * (M * Θ ^ 2)) / 2 := by
        have : 0 ≤ k * (M * Θ     ^ 2) := by positivity
        have := mul_le_mul_of_nonneg_right hc this
        linarith
      have h5 : 0 ≤ c * Θ ^ 2     * (M * hw) / 2 := by
        have : 0 ≤ c := by linarith
        positivity
      have w911673 : c * Θ ^ 2 * (M * (hw + k)) / 2 = c * (k * (M * Θ ^ 2)) / 2 + c * Θ ^ 2 * (M * hw) / 2 := by ring
      linarith
  have w458523 : 0 ≤ k * σ' * o := by positivity
  have w857782 : (1 : ℝ) ≤ T := by linarith
  have w957931 : 40 * T ≤ T ^ 10 := by
    have w004267 : (100 : ℝ) ≤ T ^ 9 := le_trans hT (le_self_pow₀ w857782 (by norm_num))
    calc 40 * T ≤ T ^ 9 * T := by nlinarith
      _ = T ^ 10 := by ring
  have hs1 : 5 * (k * σ' * o) * w461455 ≤ 5 * (k * σ' * o) * T := mul_le_mul_of_nonneg_left w705319 (by positivity)
  have w344415 : o * (k * (σ' * (w854903 + o))) ≤ k * σ' * o * (T + 1) := by
    have : w854903 + o ≤ T + 1 := by linarith
    have h := mul_le_mul_of_nonneg_left this w458523
    have e : o * (k * (σ' * (w854903 + o))) = k * σ' * o * (w854903 + o) := by ring
    rw [e]; exact h
  have w874173 : r * Y ≤ k * σ' * o * T := by
    have h1 : r * Y ≤ o * T := mul_le_mul hr (w861811.trans w705319) w597482 w116903
    have h2 : o * T ≤ k * σ' * o * T := by
      have h := mul_le_mul_of_nonneg_right w293437 (by positivity : 0 ≤ o * T)
      have e : k * σ' * o * T = k * σ' * (o * T) := by ring
      rw [e]; linarith
    linarith
  have w891750 : NF + Y ≤ k * σ' * (2 * T + 5) := by
    have h1 : k * (σ' * w698149) ≤ k * σ' * T := by
      have h := mul_le_mul_of_nonneg_left w029736 (by positivity : 0 ≤ k * σ')
      have e : k * (σ' * w698149) = k * σ' * w698149 := by ring
      rw [e]; exact h
    have h2 : k * (σ' * o) ≤ k * σ' := by
      have h := mul_le_mul_of_nonneg_left w122121 (by positivity : 0 ≤ k * σ')
      have e : k * (σ' * o) = k * σ' * o := by ring
      rw [e]; simpa using h
    have h3 : k ≤ k * σ' := le_mul_of_one_le_right w532320 hσ
    have h4 : Y ≤ k * σ' * T := by
      have : T ≤ k * σ' * T := le_mul_of_one_le_left (by linarith) w293437
      linarith [w861811.trans w705319]
    have e1 : k * (σ' * w698149 + σ' * o + 4) = k * (σ' * w698149) + k * (σ' * o) + 4 * k := by ring
    have e2 : k * σ' * (2 * T + 5) = 2 * (k * σ' * T) + 5 * (k * σ') := by ring
    linarith
  have w122819 : (NF + Y) * e₀ ≤ 11 * (k * σ' * o) * (2 * T + 5) := by
    have h1 : (NF + Y) * e₀ ≤ (k * σ' * (2 * T + 5)) * (11 * o) :=
      mul_le_mul w891750 he₀ w848723 (by positivity)
    linarith
  have w696009 : e₀ ^ 2 / 2 ≤ 61 * (k * σ' * o) := by
    have h1 : e₀ ^ 2 ≤ (11 * o) ^ 2 := pow_le_pow_left₀ w848723 he₀ 2
    have h2 : (11 * o) ^ 2 ≤ 121 * o := by nlinarith
    have h3 : o ≤ k * σ' * o := le_mul_of_one_le_left w116903 w293437
    linarith
  have w740289 : 5 * (k * σ' * o) * w461455 + o * (k * (σ' * (w854903 + o))) + r * Y + (NF + Y) * e₀ + e₀ ^ 2 / 2 ≤
      k * σ' * ε := by
    have h0 : 30 * T + 117 ≤ T ^ 10 := le_trans (by linarith) w957931
    have h1 : k * σ' * o * (30 * T + 117) ≤ k * σ' * o * T ^ 10 := mul_le_mul_of_nonneg_left h0 w458523
    have h2 : k * σ' * o * T ^ 10 ≤ k * σ' * ε := by
      have : k * σ' * (o * T ^ 10) ≤ k * σ' * ε := mul_le_mul_of_nonneg_left w167010 (by positivity)
      linarith [this]
    have w975042 : 0 ≤ k * σ' * o * T := by positivity
    linarith
  have w245841 : k * (3 * (σ' * o) + 10) * Y ≤ 3 * (k * σ' * o) * w461455 + 10 * (k * w461455) := by
    have : k * (3 * (σ' * o) + 10) * Y ≤ k * (3 * (σ' * o) + 10) * w461455 :=
      mul_le_mul_of_nonneg_left w861811 (by positivity)
    have e : k * (3 * (σ' * o) + 10) * w461455 = 3 * (k * σ' * o) * w461455 + 10 * (k * w461455) := by ring
    linarith
  have w354342 : k * ((σ' * o + 4) + σ' * o) * w461455 = 2 * (k * σ' * o) * w461455 + 4 * (k * w461455) := by ring
  linarith

end w920300.v307400.w004381
