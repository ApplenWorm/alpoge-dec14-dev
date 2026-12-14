import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace w439130.w078010

theorem w548861 {H c k' len t₀ g : ℕ} {J : ℝ} (w513829 : 0 < J) (hg : 1 ≤ g)
    (hH : H = g * (g + t₀ + 1)) (hk' : 1 ≤ k') (hw : ∀ a < len, H * (H + 2) ^ a ≤ k')
    (hc : c + 1 ≤ k') (γ' v : ℕ → ℝ)
    (hu : ∀ a < len, 0 ≤ γ' a ∧ (γ' a + 1 / g) * J ≤ v (3 * a + 1) ∧ v (3 * a + 1) ≤ g * J)
    (hU : ∀ j < 3 * len, j % 3 ≠ 1 → J ≤ v j) :
    ∀ j < 3 * len, (if j % 3 = 1 then H * (H + 2) ^ (j / 3) else c + 1) ≤ k' ∧
      0 ≤ (if j % 3 = 1 then ((H + 1) * (H + 2) ^ (j / 3) : ℕ) * γ' (j / 3) + ((t₀ : ℕ) : ℝ)
        else (c : ℝ)) ∧
      (if j % 3 = 1 then ((H + 1) * (H + 2) ^ (j / 3) : ℕ) * γ' (j / 3) + ((t₀ : ℕ) : ℝ)
        else (c : ℝ)) + 1 / k' ≤
        ((if j % 3 = 1 then H * (H + 2) ^ (j / 3) else c + 1 : ℕ) : ℝ) * (v j / J) := by
  intro j hj
  have w942730 : (1 : ℝ) ≤ k' := by exact_mod_cast hk'
  have w578897 : 1 / (k' : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; exact w942730
  have w532320 : 0 ≤ 1 / (k' : ℝ) := by positivity
  by_cases h1 : j % 3 = 1
  · simp only [h1, ite_true]
    have ha : j / 3 < len := by omega
    obtain ⟨hγ, hlo, hhi⟩ := hu (j / 3) ha
    have w300777 : 3 * (j / 3) + 1 = j := by omega
    rw [w300777] at hlo hhi
    refine ⟨hw _ ha, by positivity, ?_⟩
    have w939040 : (1 : ℝ) ≤ g := by exact_mod_cast hg
    have w921091 : (H : ℝ) = g * (g + t₀ + 1) := by rw [hH]; push_cast; ring
    have w152520 : (0 : ℝ) ≤ H := Nat.cast_nonneg H
    have hP : (1 : ℝ) ≤ ((H : ℝ) + 2) ^ (j / 3) := one_le_pow₀ (by linarith)
    set P : ℝ := ((H : ℝ) + 2) ^ (j / 3) with w799076
    have w087302 : γ' (j / 3) + 1 / g ≤ v j / J := by rw [le_div_iff₀ w513829]; exact hlo
    have w167722 : γ' (j / 3) + 1 / g ≤ g := le_of_mul_le_mul_right (hlo.trans hhi) w513829
    have w549444 : 0 ≤ 1 / (g : ℝ) := by positivity
    have w783283 : (H : ℝ) * (1 / g) = g + t₀ + 1 := by
      rw [w921091]; field_simp
    have w767865 : 0 ≤ (H : ℝ) * P := by positivity
    have w586911 : (H : ℝ) * P * (γ' (j / 3) + 1 / g) ≤ (H : ℝ) * P * (v j / J) :=
      mul_le_mul_of_nonneg_left w087302 w767865
    have w651658 : (H : ℝ) * P * (γ' (j / 3) + 1 / g) = H * P * γ' (j / 3) + P * (g + t₀ + 1) := by
      rw [← w783283]; ring
    have hd : 0 ≤ (g : ℝ) + t₀ + 1 - γ' (j / 3) := by linarith
    have step3 : 0 ≤ (P - 1) * ((g : ℝ) + t₀ + 1 - γ' (j / 3)) := mul_nonneg (by linarith) hd
    push_cast
    rw [← w799076]
    nlinarith
  · simp only [h1, ite_false]
    refine ⟨hc, by positivity, ?_⟩
    have w573381 : J ≤ v j := hU j hj h1
    have w087302 : 1 ≤ v j / J := by rw [le_div_iff₀ w513829]; linarith
    have hc0 : (0 : ℝ) ≤ c := by positivity
    push_cast
    nlinarith

end w439130.w078010
