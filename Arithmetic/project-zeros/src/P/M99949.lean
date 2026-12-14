module

public import P.M10674

@[expose] public section

noncomputable section

namespace w920300.w541013.w184827

open w357961 w903466

variable {X : Type*} [MetricSpace X] [w903466 X] [v767560 X]

theorem w692930 {x₁ x₂ Φ R : X} {s ε : ℝ} (hs : 0 ≤ s) (hε : 0 ≤ ε) (h₁ : w225675 x₁ ≤ s + ε)
    (h₂ : w225675 x₂ ≤ s + ε) (hΦ : dist Φ R ≤ s + ε) (h₁' : s ^ 2 - ε ≤ w530770 Φ x₁) (h₂' : s ^ 2 - ε ≤ w530770 Φ x₂)
    (hR : w530770 R (x₁ ⊞₂ x₂) ≤ w225675 (x₁ ⊞₂ x₂) * ε) : dist x₁ x₂ ^ 2 ≤ 8 * ε * (3 * s + 2 * ε + 1) := by
  have hb := w828581 Φ x₁ x₂
  have hl : w530770 (x₁ ⊞₂ x₂) Φ - w530770 (x₁ ⊞₂ x₂) R ≤ w225675 (x₁ ⊞₂ x₂) * dist Φ R := w000746 _ _ _
  rw [w044525 (x₁ ⊞₂ x₂) Φ, w044525 (x₁ ⊞₂ x₂) R] at hl
  have hn := w603083 (x₁ ⊞₂ x₂)
  have hn₁ := w603083 x₁
  have hn₂ := w603083 x₂
  have key : 2 * (s ^ 2 - ε) ≤ w225675 (x₁ ⊞₂ x₂) * (s + 2 * ε) := by nlinarith
  have hd : dist x₁ x₂ ^ 2 = 2 * (w225675 x₁ ^ 2 + w225675 x₂ ^ 2) - w225675 (x₁ ⊞₂ x₂) ^ 2 := by
    rw [v758105, w909958]; ring
  have hsq : w225675 x₁ ^ 2 + w225675 x₂ ^ 2 ≤ 2 * (s + ε) ^ 2 := by nlinarith
  rw [hd]
  rcases le_or_gt (s ^ 2) ε with w671154 | w671154
  · nlinarith
  · have hpos : 0 < s + 2 * ε := by nlinarith
    have w053627 : (2 * (s ^ 2 - ε)) ^ 2 ≤ (w225675 (x₁ ⊞₂ x₂) * (s + 2 * ε)) ^ 2 :=
      pow_le_pow_left₀ (by nlinarith) key 2
    have w724196 : (4 * (s + ε) ^ 2 - 8 * ε * (3 * s + 2 * ε + 1)) * (s + 2 * ε) ^ 2 ≤
        (2 * (s ^ 2 - ε)) ^ 2 := by
      nlinarith [mul_nonneg hε hs, mul_nonneg (mul_nonneg hε hs) hs, mul_nonneg (mul_nonneg hε hε) hs,
        mul_nonneg hε (mul_nonneg hε hε)]
    have hq : 4 * (s + ε) ^ 2 - 8 * ε * (3 * s + 2 * ε + 1) ≤ w225675 (x₁ ⊞₂ x₂) ^ 2 := by
      have h3 : (4 * (s + ε) ^ 2 - 8 * ε * (3 * s + 2 * ε + 1)) * (s + 2 * ε) ^ 2 ≤
          w225675 (x₁ ⊞₂ x₂) ^ 2 * (s + 2 * ε) ^ 2 := by nlinarith
      exact le_of_mul_le_mul_right h3 (by positivity)
    nlinarith

end w920300.w541013.w184827

end
