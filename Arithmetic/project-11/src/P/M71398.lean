import P.M10391

section

noncomputable section
namespace w403962.w926509
open w439130 w439130.v447140 MvPolynomial

theorem w957920 {n d k K h e t₀ : ℕ} {κ w844682 ly J lam s : ℝ} (hG : w053542 n d k K
    h e t₀ κ) (hlH : 0 < w844682)
    (w331628 : w844682 ≤ ly) (w513829 : J = 4 * ((d : ℝ) + 2) * w844682) (w605702 : lam = w844682 / J) (hs : s = 1 / ((K : ℝ) +
        e)) :
    0 ≤ lam * ((1 + s) * (K + e) - κ * ((t₀ : ℝ) - 1)) ∧
      lam * ((1 + s) * (K + e) - κ * ((t₀ : ℝ) - 1)) + 1 / k ≤ K * (ly / J) := by
  obtain ⟨-, -, w430520, -, -, -, -, -, -, w974735, w800715⟩ := hG
  have hD : (0 : ℝ) < (d : ℝ) + 2 := by positivity
  have w021406 : (4 : ℝ) ≤ (K : ℝ) + e := by exact_mod_cast w430520
  have w281186 : 0 < J := by rw [w513829]; positivity
  have w001029 : lam = 1 / (4 * ((d : ℝ) + 2)) := by
    rw [w605702, w513829]; field_simp
  have w740422 : 0 ≤ lam := by rw [w001029]; positivity
  have hsK : (1 + s) * ((K : ℝ) + e) = K + e + 1 := by
    rw [hs]; field_simp
  rw [hsK]
  refine ⟨mul_nonneg w740422 (by linarith), ?_⟩
  have h1 : (K : ℝ) * lam ≤ K * (ly / J) := by
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg K)
    rw [w605702]; exact div_le_div_of_nonneg_right w331628 w281186.le
  have h2 : 1 / (k : ℝ) ≤ lam * (κ * ((t₀ : ℝ) - 1) - e - 1) := by
    have h3 : 4 * ((d : ℝ) + 2) / k ≤ κ * ((t₀ : ℝ) - 1) - e - 1 := by linarith
    calc 1 / (k : ℝ) = 1 / (4 * ((d : ℝ) + 2)) * (4 * ((d : ℝ) + 2) / k) := by
          field_simp
      _ ≤ _ := by rw [w001029]; exact mul_le_mul_of_nonneg_left h3 (by positivity)
  have h4 : lam * ((K : ℝ) + e + 1 - κ * ((t₀ : ℝ) - 1)) =
      K * lam - lam * (κ * ((t₀ : ℝ) - 1) - e - 1) := by ring
  rw [h4]
  linarith

theorem w502415 {n d k K h e t₀ : ℕ} {κ w844682 lx ly J lam s : ℝ} (hG : w053542 n d k
    K h e t₀ κ) (hlH : 0 < w844682)
    (w246520 : w844682 ≤ lx) (w331628 : w844682 ≤ ly) (w513829 : J = 4 * ((d : ℝ) + 2) * w844682) (w605702 : lam = w844682 / J)
    (hs : s = 1 / ((K : ℝ) + e)) :
    0 ≤ lam * (4 * h * (1 + s)) ∧ lam * (4 * h * (1 + s)) + 1 / k ≤ (3 * h : ℕ) * (lx / J) + (3 * h
        : ℕ) * (ly / J) := by
  obtain ⟨-, hh, w430520, -, -, -, -, hdk, -, -, -⟩ := hG
  have hD : (0 : ℝ) < (d : ℝ) + 2 := by positivity
  have w021406 : (4 : ℝ) ≤ (K : ℝ) + e := by exact_mod_cast w430520
  have hh' : (1 : ℝ) ≤ h := by exact_mod_cast hh
  have w499992 : 4 * ((d : ℝ) + 2) ≤ k := by exact_mod_cast hdk
  have w281186 : 0 < J := by rw [w513829]; positivity
  have w001029 : lam = 1 / (4 * ((d : ℝ) + 2)) := by
    rw [w605702, w513829]; field_simp
  have w740422 : 0 ≤ lam := by rw [w001029]; positivity
  have hs0 : 0 ≤ s := by rw [hs]; positivity
  have w122819 : s ≤ 1 / 4 := by
    rw [hs]; exact one_div_le_one_div_of_le (by norm_num) w021406
  refine ⟨mul_nonneg w740422 (by positivity), ?_⟩
  have hx : lam ≤ lx / J := by rw [w605702]; exact div_le_div_of_nonneg_right w246520 w281186.le
  have hy : lam ≤ ly / J := by rw [w605702]; exact div_le_div_of_nonneg_right w331628 w281186.le
  have hx3 : (3 * h : ℕ) * lam ≤ (3 * h : ℕ) * (lx / J) := mul_le_mul_of_nonneg_left hx
      (Nat.cast_nonneg _)
  have w722886 : (3 * h : ℕ) * lam ≤ (3 * h : ℕ) * (ly / J) := mul_le_mul_of_nonneg_left hy
      (Nat.cast_nonneg _)
  have w721173 : (lam * 4 * h) * s ≤ (lam * 4 * h) * (1 / 4) :=
    mul_le_mul_of_nonneg_left w122819 (by positivity)
  have hk : 1 / (k : ℝ) ≤ h * lam := by
    calc 1 / (k : ℝ) ≤ 1 / (4 * ((d : ℝ) + 2)) := one_div_le_one_div_of_le (by positivity) w499992
      _ = 1 * lam := by rw [w001029, one_mul]
      _ ≤ h * lam := mul_le_mul_of_nonneg_right hh' w740422
  push_cast at hx3 w722886 ⊢
  have h5 : lam * (4 * h * (1 + s)) = 4 * h * lam + (lam * 4 * h) * s := by ring
  rw [h5]
  linarith

end w403962.w926509
