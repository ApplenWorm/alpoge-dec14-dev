module
public import Mathlib

@[expose] public section

noncomputable section
namespace w920300.w665743.w607686

theorem w459509 (k : ℕ) (a b : ℝ) : ∃ N : ℝ, ∀ y : ℝ, N ≤ y → a * Real.log y ^ k + b ≤ y := by
  have hc : (0 : ℝ) < 1 / (2 * (|a| + 1)) := by positivity
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.1 ((Real.isLittleO_pow_log_id_atTop (n := k)).bound hc)
  refine ⟨max N₁ (max (2 * |b|) 0), fun y hy => ?_⟩
  have hy0 : 0 ≤ y := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hy
  have hb : 2 * |b| ≤ y := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hy
  have h1 := hN₁ y (le_trans (le_max_left _ _) hy)
  simp only [Real.norm_eq_abs, id_eq, abs_of_nonneg hy0] at h1
  have h2 : a * Real.log y ^ k ≤ |a| * |Real.log y ^ k| := by
    rw [← abs_mul]; exact le_abs_self _
  have h3 : |a| * |Real.log y ^ k| ≤ |a| * (1 / (2 * (|a| + 1)) * y) :=
    mul_le_mul_of_nonneg_left h1 (abs_nonneg a)
  have hac : |a| * (1 / (2 * (|a| + 1))) ≤ 1 / 2 := by
    rw [mul_one_div, div_le_iff₀ (by positivity)]; linarith
  have h4 : |a| * (1 / (2 * (|a| + 1)) * y) ≤ 1 / 2 * y := by
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hac hy0
  linarith [le_abs_self b]

theorem w519862 (ϑ : ℝ) (w370961 : 0 < ϑ) (k : ℕ) (a b : ℝ) :
    ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → a * Real.log x ^ k + b ≤ x ^ ϑ := by
  obtain ⟨N, hN⟩ := w459509 k (a / ϑ ^ k) b
  have hN1 : (0 : ℝ) ≤ max N 1 := le_trans zero_le_one (le_max_right N 1)
  refine ⟨max 1 ((max N 1) ^ ϑ⁻¹), fun x hx => ?_⟩
  have hx1 : 1 ≤ x := le_trans (le_max_left _ _) hx
  have hx0 : 0 < x := by linarith
  have hy : N ≤ x ^ ϑ := by
    have h1 : (max N 1) ^ ϑ⁻¹ ≤ x := le_trans (le_max_right _ _) hx
    have h2 := Real.rpow_le_rpow (Real.rpow_nonneg hN1 _) h1 w370961.le
    rw [Real.rpow_inv_rpow hN1 w370961.ne'] at h2
    exact le_trans (le_max_left _ _) h2
  have h := hN _ hy
  rw [Real.log_rpow hx0, mul_pow, ← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero _ w370961.ne')] at h
  exact h

theorem w215739 {x T : ℝ} {c : ℕ} (hx : 1 ≤ x) (hT : x ^ c ≤ T) {r α : ℝ} (hr : 0 ≤ r)
    (hα : α ≤ c * r) : x ^ α ≤ T ^ r :=
  calc x ^ α ≤ x ^ ((c : ℝ) * r) := Real.rpow_le_rpow_of_exponent_le hx hα
    _ = (x ^ c) ^ r := Real.rpow_natCast_mul (by linarith) c r
    _ ≤ T ^ r := Real.rpow_le_rpow (pow_nonneg (by linarith) c) hT hr

theorem w173978 {x T : ℝ} {c : ℕ} (hx : 1 ≤ x) (hT : x ^ c ≤ T) {r : ℝ} {k : ℕ} (hr : 0 ≤ r)
    (hk : (k : ℝ) ≤ c * r) : x ^ k ≤ T ^ r := by
  rw [← Real.rpow_natCast]; exact w215739 hx hT hr hk

theorem w250943 {x T : ℝ} {c : ℕ} (hx : 1 ≤ x) (hT : x ^ c ≤ T) {r α : ℝ} (hr : 0 ≤ r)
    (hα : α ≤ c * r) : T ^ (-r) ≤ x ^ (-α) := by
  have hx0 : 0 < x := by linarith
  have w404670 : 0 ≤ T := le_trans (pow_nonneg hx0.le c) hT
  rw [Real.rpow_neg w404670, Real.rpow_neg hx0.le]
  exact inv_anti₀ (Real.rpow_pos_of_pos hx0 α) (w215739 hx hT hr hα)

theorem w684526 (c₂ CP ϑ : ℝ) (w370961 : 0 < ϑ) : ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x →
    ∀ n : ℕ, x ^ ϑ ≤ n → (n : ℝ) ≤ x ^ (0.95 : ℝ) → ∀ m G e₀ : ℕ, m ≤ n →
      (G : ℝ) ≤ 2 * (4 * c₂ / Real.log 2) * Real.log n + 2 → (e₀ : ℝ) ≤ CP * n * Real.log n →
      ((e₀ + (G + 1) * m : ℕ) : ℝ) ≤ n * Real.log x ^ 2 := by
  refine ⟨max 1 (Real.exp (max CP 0 + |2 * (4 * c₂ / Real.log 2)| + 3)),
    fun x hx n hxn hnx m G e₀ hmn hG he₀ => ?_⟩
  have hx1 : 1 ≤ x := le_trans (le_max_left _ _) hx
  have hx0 : 0 < x := by linarith
  have w646646 : 0 ≤ max CP 0 := le_max_right _ _
  have w532320 : 0 ≤ |2 * (4 * c₂ / Real.log 2)| := abs_nonneg _
  have hL : max CP 0 + |2 * (4 * c₂ / Real.log 2)| + 3 ≤ Real.log x := by
    rw [Real.le_log_iff_exp_le hx0]; exact le_trans (le_max_right _ _) hx
  have hn1 : (1 : ℝ) ≤ n := le_trans (Real.one_le_rpow hx1 w370961.le) hxn
  have w719159 : (n : ℝ) ≤ x := le_trans hnx (by
    calc x ^ (0.95 : ℝ) ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
      _ = x := Real.rpow_one x)
  have w178860 : 0 ≤ Real.log n := Real.log_nonneg hn1
  have hln : Real.log n ≤ Real.log x := Real.log_le_log (by linarith) w719159
  have w143865 : (0 : ℝ) ≤ n := by linarith
  have hmn' : (m : ℝ) ≤ n := by exact_mod_cast hmn
  have he : (e₀ : ℝ) ≤ max CP 0 * n * Real.log x :=
    calc (e₀ : ℝ) ≤ CP * n * Real.log n := he₀
      _ ≤ max CP 0 * n * Real.log n :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) w143865) w178860
      _ ≤ max CP 0 * n * Real.log x := mul_le_mul_of_nonneg_left hln (mul_nonneg w646646 w143865)
  have w794563 : 2 * (4 * c₂ / Real.log 2) * Real.log n ≤ |2 * (4 * c₂ / Real.log 2)| * Real.log x :=
    le_trans (mul_le_mul_of_nonneg_right (le_abs_self _) w178860) (mul_le_mul_of_nonneg_left hln w532320)
  have hG' : (G : ℝ) + 1 ≤ |2 * (4 * c₂ / Real.log 2)| * Real.log x + 3 := by linarith
  have w723505 : ((G : ℝ) + 1) * m ≤ (|2 * (4 * c₂ / Real.log 2)| * Real.log x + 3) * n :=
    mul_le_mul hG' hmn' (Nat.cast_nonneg _) (by nlinarith)
  have w257914 := mul_le_mul_of_nonneg_right hL (show 0 ≤ Real.log x by linarith)
  have hq : max CP 0 * Real.log x + |2 * (4 * c₂ / Real.log 2)| * Real.log x + 3 ≤ Real.log x ^ 2 := by
    nlinarith
  have w516914 := mul_le_mul_of_nonneg_left hq w143865
  push_cast
  nlinarith

end w920300.w665743.w607686

