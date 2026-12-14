import Mathlib
import P.M25747

set_option autoImplicit false

namespace w581521.w260135

theorem w831414 (S : w911996) : w860021 S := by
  intro w105017 hE hC hA D U₀ w829616
  obtain ⟨w794073, hcs⟩ := w105017 D
  obtain ⟨ce, hce⟩ := hE D
  obtain ⟨cc, hcc⟩ := hC D U₀ w829616
  obtain ⟨w032096, hca⟩ := hA D U₀ w829616
  refine ⟨cc + ce + w032096, fun y hy k η w660186 w094721 => ?_⟩
  obtain ⟨⟨𝔢, U, w554030⟩, -, -, w813456⟩ := hcs y w660186.1
  obtain ⟨N, hN, w729679⟩ := hcc y hy k η w660186 w094721
  obtain ⟨N', hN', hN'le⟩ := hce y k η 𝔢 w660186 w094721 w554030.1
  obtain ⟨N'', w862039, w341391⟩ := hca y hy k η w660186 w094721 U 𝔢 w554030
  refine ⟨N * N' * N'', (w813456 𝔢 U w554030).2.2 N N' N'' hN hN' w862039, ?_⟩
  have hX : (0 : ℝ) ≤ (Module.finrank ℚ k : ℝ) + η + 2 := by
    have := w094721.1; positivity
  push_cast
  rw [pow_add, pow_add]
  exact mul_le_mul (mul_le_mul w729679 hN'le (by positivity) (pow_nonneg hX _)) w341391 (by positivity)
    (mul_nonneg (pow_nonneg hX _) (pow_nonneg hX _))

end w581521.w260135
