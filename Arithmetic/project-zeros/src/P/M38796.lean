module
public import P.M19241

@[expose] public section

noncomputable section
namespace w883580.w648824

theorem w811488 {lo lam : ℝ} (hlo : 0 < lo) (w605702 : 0 < lam) {k m : ℕ} (hm : 1 ≤ m)
    (hk : k = ⌈lam / lo⌉₊ * m) : 0 < lam / k ∧ lam / k ≤ lo := by
  have hq : 0 < lam / lo := div_pos w605702 hlo
  have hc : 0 < ⌈lam / lo⌉₊ := Nat.ceil_pos.mpr hq
  have hcR : (0 : ℝ) < (⌈lam / lo⌉₊ : ℝ) := Nat.cast_pos.mpr hc
  have w944736 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have w942730 : (k : ℝ) = (⌈lam / lo⌉₊ : ℝ) * m := by rw [hk]; push_cast; ring
  have w306636 : (0 : ℝ) < k := by rw [w942730]; nlinarith
  have hle : lam / lo ≤ k := by
    rw [w942730]
    have := Nat.le_ceil (lam / lo)
    nlinarith
  refine ⟨div_pos w605702 w306636, ?_⟩
  rw [div_le_iff₀ w306636]
  rw [div_le_iff₀ hlo] at hle
  linarith

theorem w764567 {lo hi : ℝ} (hlo : 0 < lo) (hlh : lo < hi) {k : ℕ} (hk : 8 * hi / lo + 1 ≤ k) :
    0 < 2 * lo * (1 - 1 / (k : ℝ)) ∧ 2 * lo * (1 - 1 / (k : ℝ)) < k * (2 * lo * (1 - 1 / (k : ℝ))) ∧
      2 * lo * (1 / (2 * lo * (1 - 1 / (k : ℝ))) - 1 / (k * (2 * lo * (1 - 1 / (k : ℝ))))) = 1 ∧
      8 * hi ≤ k * (2 * lo * (1 - 1 / (k : ℝ))) := by
  have w376869 : 8 < 8 * hi / lo := by rw [lt_div_iff₀ hlo]; nlinarith
  have w578897 : (1 : ℝ) < k := by linarith
  have w306636 : (0 : ℝ) < k := by linarith
  have w895601 : (k : ℝ) ≠ 0 := w306636.ne'
  have hinv : 1 / (k : ℝ) < 1 := by rw [div_lt_one w306636]; exact w578897
  have ht : 0 < 2 * lo * (1 - 1 / (k : ℝ)) := by
    have : 0 < 1 - 1 / (k : ℝ) := by linarith
    positivity
  have w666504 : (k : ℝ) * (2 * lo * (1 - 1 / (k : ℝ))) = 2 * lo * (k - 1) := by
    field_simp
  have hsub : 8 * hi ≤ lo * (k - 1) := by
    have : 8 * hi / lo ≤ k - 1 := by linarith
    rw [div_le_iff₀ hlo] at this
    linarith
  refine ⟨ht, lt_mul_of_one_lt_left ht w578897, ?_, ?_⟩
  · have w534135 : (k : ℝ) - 1 ≠ 0 := by linarith
    rw [w666504]
    have ht' : 2 * lo * (1 - 1 / (k : ℝ)) = 2 * lo * (k - 1) / k := by field_simp
    rw [ht']
    field_simp
  · rw [w666504]
    nlinarith

theorem w997753 {lam : ℝ} (w605702 : 0 < lam) {k : ℕ} (hk : 0 < k) (μ : ℝ) :
    w464261 (lam / k) lam μ = 2 * min 1 (μ * k / lam) - 1 - 2 * μ / lam := by
  have w895601 : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  unfold w464261
  have : μ / (lam / k) = μ * k / lam := by field_simp
  rw [this]
  ring

end w883580.w648824
