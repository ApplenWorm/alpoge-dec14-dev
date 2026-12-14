module

public import Mathlib

@[expose] public section

noncomputable section
namespace w883580

theorem w012830 {β T w056814 w139207 e e₁ R₀ Ord : ℝ} {k q : ℕ} (hT : 100 ≤ T) (hβ : T ^ 200 ≤ β) (w536209 : w139207 ≤ β * T ^ 2)
    (w354103 : 0 ≤ w139207) (w190548 : 0 ≤ w056814 * e) (w710385 : w056814 * e ≤ β / T ^ 10) (he₁ : 0 ≤ e₁) (w681563 : e₁ ≤ β / T ^ 10)
    (hk : T ^ 60 ≤ k) (hq : β / T ^ 10 ≤ q) (hq' : (q : ℝ) ≤ β / T ^ 10 + 1) (hR₀ : 0 ≤ R₀)
    (w546219 : R₀ ≤ 3 * β * T ^ 6) (w230038 : 0 ≤ Ord) (w190030 : Ord ≤ β ^ 2 * T ^ 40) :
    2 * (3 * (e₁ + w056814 * e) + 2 * w139207 * T ^ 2 / k + 10) +
        √(4 * (8 * q * R₀ + 4 * (R₀ + 1) * Ord / (q * k) + 20 * (R₀ + 1))) ≤ β / T := by
  have w404670 : 0 < T := by linarith
  have w857782 : 1 ≤ T := by linarith
  have hP : 0 < T ^ 10 := by positivity
  obtain ⟨B, w332491⟩ : ∃ B : ℝ, B = β / T ^ 10 := ⟨_, rfl⟩
  rw [← w332491] at w710385 w681563 hq hq'
  have w168702 : β = B * T ^ 10 := by rw [w332491, div_mul_cancel₀ _ hP.ne']
  clear w332491
  subst w168702
  have w190399 : T ^ 190 ≤ B := by
    have h : T ^ 190 * T ^ 10 ≤ B * T ^ 10 := by rw [← pow_add]; exact hβ
    exact le_of_mul_le_mul_right h hP
  have hB : 100 ≤ B := le_trans hT (le_trans (le_self_pow₀ w857782 (by norm_num)) w190399)
  have hB0 : 0 < B := by linarith
  have w532320 : (0 : ℝ) < k := lt_of_lt_of_le (by positivity) hk
  have w190203 : (0 : ℝ) < q := by linarith
  have w912812 : (0 : ℝ) < q * k := mul_pos w190203 w532320
  have hE : e₁ + w056814 * e ≤ 2 * B := by linarith
  have w569676 : w139207 * T ^ 2 / k ≤ B := by
    rw [div_le_iff₀ w532320]
    calc w139207 * T ^ 2 ≤ (B * T ^ 10 * T ^ 2) * T ^ 2 := mul_le_mul_of_nonneg_right w536209 (by positivity)
      _ = B * T ^ 14 := by ring
      _ ≤ B * T ^ 60 := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ w857782 (by norm_num)) hB0.le
      _ ≤ B * k := mul_le_mul_of_nonneg_left hk hB0.le
  have w385587 : Ord / (q * k) ≤ B := by
    rw [div_le_iff₀ w912812]
    calc Ord ≤ (B * T ^ 10) ^ 2 * T ^ 40 := w190030
      _ = B * (B * T ^ 60) := by ring
      _ ≤ B * (q * k) := mul_le_mul_of_nonneg_left (mul_le_mul hq hk (by positivity) w190203.le) hB0.le
  have hR : R₀ ≤ 3 * (B * T ^ 16) := by
    calc R₀ ≤ 3 * (B * T ^ 10) * T ^ 6 := w546219
      _ = 3 * (B * T ^ 16) := by ring
  have w821773 : 1 ≤ B * T ^ 16 := one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ w857782)
  have w423175 : (q : ℝ) ≤ 2 * B := by linarith
  have t1 : (q : ℝ) * R₀ ≤ (2 * B) * (3 * (B * T ^ 16)) := mul_le_mul w423175 hR hR₀ (by linarith)
  have t2 : (R₀ + 1) * Ord / (q * k) ≤ (4 * (B * T ^ 16)) * B := by
    rw [mul_div_assoc]
    exact mul_le_mul (by linarith) w385587 (div_nonneg w230038 w912812.le) (by linarith)
  have w823203 : 20 * (R₀ + 1) ≤ B * (B * T ^ 16) := by
    have h80 := mul_le_mul_of_nonneg_right (show (80 : ℝ) ≤ B by linarith)
      (show 0 ≤ B * T ^ 16 by positivity)
    linarith
  have hsq : (17 * (B * T ^ 8)) ^ 2 = 289 * (B * (B * T ^ 16)) := by ring
  have w808111 : 0 ≤ B * (B * T ^ 16) := by positivity
  have w660186 : 4 * (8 * q * R₀ + 4 * (R₀ + 1) * Ord / (q * k) + 20 * (R₀ + 1)) ≤ (17 * (B * T ^ 8)) ^ 2 := by
    have e1 : 8 * (q : ℝ) * R₀ = 8 * (q * R₀) := by ring
    have e2 : 4 * (R₀ + 1) * Ord / (q * k) = 4 * ((R₀ + 1) * Ord / (q * k)) := by ring
    have w694113 : (2 * B) * (3 * (B * T ^ 16)) = 6 * (B * (B * T ^ 16)) := by ring
    have w033666 : (4 * (B * T ^ 16)) * B = 4 * (B * (B * T ^ 16)) := by ring
    rw [hsq, e1, e2]
    linarith
  have hS : √(4 * (8 * q * R₀ + 4 * (R₀ + 1) * Ord / (q * k) + 20 * (R₀ + 1))) ≤ 17 * (B * T ^ 8) :=
    (Real.sqrt_le_left (by positivity)).mpr w660186
  have hr : B * T ^ 10 / T = B * T ^ 9 := by
    rw [div_eq_iff w404670.ne']
    ring
  have w376869 : B ≤ B * T ^ 8 := le_mul_of_one_le_right hB0.le (one_le_pow₀ w857782)
  have w004267 : 100 * (B * T ^ 8) ≤ B * T ^ 9 := by
    calc 100 * (B * T ^ 8) ≤ T * (B * T ^ 8) := mul_le_mul_of_nonneg_right hT (by positivity)
      _ = B * T ^ 9 := by ring
  have w574061 : 2 * w139207 * T ^ 2 / k = 2 * (w139207 * T ^ 2 / k) := by ring
  rw [hr, w574061]
  linarith

theorem w554975 {β T ρ err : ℝ} (hT : 100 ≤ T) (hρ : 0 ≤ ρ) (w694965 : ρ ≤ T) (w032394 : 0 ≤ err)
    (w476890 : err ≤ β ^ 2 * T ^ 30) :
    (1 + 1 / (1 / T)) * (5 * (1 + ρ) * err) ≤ β ^ 2 * T ^ 40 := by
  have w857782 : 1 ≤ T := by linarith
  rw [one_div_one_div]
  have h1 : 5 * (1 + ρ) * err ≤ 5 * (1 + T) * (β ^ 2 * T ^ 30) :=
    mul_le_mul (by linarith) w476890 w032394 (by linarith)
  have h2 : (1 + T) * (5 * (1 + ρ) * err) ≤ (1 + T) * (5 * (1 + T) * (β ^ 2 * T ^ 30)) :=
    mul_le_mul_of_nonneg_left h1 (by linarith)
  have w795835 : 100 ≤ T ^ 8 := le_trans hT (le_self_pow₀ w857782 (by norm_num))
  have h3 : 5 * (1 + T) * (1 + T) ≤ T ^ 10 := by
    have w715732 : T ^ 2 * 100 ≤ T ^ 2 * T ^ 8 := mul_le_mul_of_nonneg_left w795835 (by positivity)
    have w754179 : T ^ 10 = T ^ 2 * T ^ 8 := by ring
    rw [w754179]
    nlinarith
  calc (1 + T) * (5 * (1 + ρ) * err) ≤ (1 + T) * (5 * (1 + T) * (β ^ 2 * T ^ 30)) := h2
    _ = (5 * (1 + T) * (1 + T)) * (β ^ 2 * T ^ 30) := by ring
    _ ≤ T ^ 10 * (β ^ 2 * T ^ 30) := mul_le_mul_of_nonneg_right h3 (by positivity)
    _ = β ^ 2 * T ^ 40 := by ring

end w883580
