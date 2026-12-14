import P.M11240

noncomputable section

open Complex

namespace w439130.w772194.w770340

private lemma w487588 (b₀ b₁ b₂ b₃ t : ℂ) :
    ‖b₀ + t * b₁ + t ^ 2 * b₂ + t ^ 3 * b₃‖ ^ 2 - (‖b₀‖ ^ 2 + 2 * (t * (star b₀ * b₁)).re +
      (‖t‖ ^ 2 * ‖b₁‖ ^ 2 + 2 * (t ^ 2 * (star b₀ * b₂)).re)) =
    2 * (t ^ 3 * (star b₀ * b₃)).re + 2 * (star (t * b₁) * (t ^ 2 * (b₂ + t * b₃))).re +
      ‖t‖ ^ 4 * ‖b₂ + t * b₃‖ ^ 2 := by
  have h4 : ‖t‖ ^ 4 = ‖t‖ ^ 2 * ‖t‖ ^ 2 := by ring
  rw [h4]
  simp only [Complex.sq_norm]
  simp only [Complex.normSq_apply, pow_succ, pow_zero, one_mul, Complex.mul_re, Complex.mul_im,
    Complex.add_re, Complex.add_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring

private lemma w362212 (b₀ b₁ b₂ b₃ t : ℂ) (ht : ‖t‖ ≤ 1) :
    |‖b₀ + t * b₁ + t ^ 2 * b₂ + t ^ 3 * b₃‖ ^ 2 - (‖b₀‖ ^ 2 + 2 * (t * (star b₀ * b₁)).re +
      (‖t‖ ^ 2 * ‖b₁‖ ^ 2 + 2 * (t ^ 2 * (star b₀ * b₂)).re))| ≤
    8 * ‖t‖ ^ 3 * (‖b₀‖ ^ 2 + ‖b₁‖ ^ 2 + ‖b₂‖ ^ 2 + ‖b₃‖ ^ 2) := by
  rw [w487588]
  set r := ‖t‖ with hr
  have h0 : 0 ≤ r := norm_nonneg t
  have e1 : |(t ^ 3 * (star b₀ * b₃)).re| ≤ r ^ 3 * (‖b₀‖ * ‖b₃‖) := by
    refine (abs_re_le_norm _).trans (le_of_eq ?_)
    simp [norm_pow, hr]
  have e2 : |(star (t * b₁) * (t ^ 2 * (b₂ + t * b₃))).re| ≤ r ^ 3 * (‖b₁‖ * (‖b₂‖ + ‖b₃‖)) := by
    refine (abs_re_le_norm _).trans ?_
    have : ‖b₂ + t * b₃‖ ≤ ‖b₂‖ + ‖b₃‖ := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul]
      nlinarith [norm_nonneg b₃]
    rw [norm_mul, norm_star, norm_mul, norm_mul, norm_pow, ← hr]
    have := mul_le_mul_of_nonneg_left this (mul_nonneg (mul_nonneg h0 (norm_nonneg b₁)) (pow_nonneg h0 2))
    calc r * ‖b₁‖ * (r ^ 2 * ‖b₂ + t * b₃‖) = r * ‖b₁‖ * r ^ 2 * ‖b₂ + t * b₃‖ := by ring
      _ ≤ r * ‖b₁‖ * r ^ 2 * (‖b₂‖ + ‖b₃‖) := this
      _ = r ^ 3 * (‖b₁‖ * (‖b₂‖ + ‖b₃‖)) := by ring
  have w694113 : ‖b₂ + t * b₃‖ ^ 2 ≤ (‖b₂‖ + ‖b₃‖) ^ 2 := by
    have : ‖b₂ + t * b₃‖ ≤ ‖b₂‖ + ‖b₃‖ := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul]
      nlinarith [norm_nonneg b₃]
    exact pow_le_pow_left₀ (norm_nonneg _) this 2
  have w773159 : r ^ 4 ≤ r ^ 3 := by
    calc r ^ 4 = r ^ 3 * r := by ring
      _ ≤ r ^ 3 * 1 := mul_le_mul_of_nonneg_left ht (pow_nonneg h0 3)
      _ = r ^ 3 := by ring
  have n0 := norm_nonneg b₀
  have n1 := norm_nonneg b₁
  have w570428 := norm_nonneg b₂
  have w074350 := norm_nonneg b₃
  have w080042 : 0 ≤ r ^ 3 := pow_nonneg h0 3
  have hsq : 0 ≤ ‖b₂ + t * b₃‖ ^ 2 := sq_nonneg _
  calc _ ≤ |2 * (t ^ 3 * (star b₀ * b₃)).re| + |2 * (star (t * b₁) * (t ^ 2 * (b₂ + t * b₃))).re| +
        |r ^ 4 * ‖b₂ + t * b₃‖ ^ 2| := abs_add_three _ _ _
    _ ≤ 2 * (r ^ 3 * (‖b₀‖ * ‖b₃‖)) + 2 * (r ^ 3 * (‖b₁‖ * (‖b₂‖ + ‖b₃‖))) + r ^ 3 * (‖b₂‖ + ‖b₃‖) ^ 2 := by
        rw [abs_mul, abs_mul, abs_two, abs_of_nonneg (by positivity : (0:ℝ) ≤ r ^ 4 * ‖b₂ + t * b₃‖ ^ 2)]
        exact add_le_add (add_le_add (by linarith [e1]) (by linarith [e2])) (mul_le_mul w773159 w694113 hsq w080042)
    _ ≤ 8 * r ^ 3 * (‖b₀‖ ^ 2 + ‖b₁‖ ^ 2 + ‖b₂‖ ^ 2 + ‖b₃‖ ^ 2) := by
        have : 2 * (‖b₀‖ * ‖b₃‖) + 2 * (‖b₁‖ * (‖b₂‖ + ‖b₃‖)) + (‖b₂‖ + ‖b₃‖) ^ 2 ≤
            8 * (‖b₀‖ ^ 2 + ‖b₁‖ ^ 2 + ‖b₂‖ ^ 2 + ‖b₃‖ ^ 2) := by
          nlinarith [sq_nonneg (‖b₀‖ - ‖b₃‖), sq_nonneg (‖b₁‖ - ‖b₂‖), sq_nonneg (‖b₁‖ - ‖b₃‖),
            sq_nonneg (‖b₂‖ - ‖b₃‖)]
        nlinarith [mul_le_mul_of_nonneg_left this w080042]

theorem w631385 {N : ℕ} (a₀ a₁ a₂ a₃ : Fin N → ℂ) (t : ℂ) (ht : ‖t‖ ≤ 1) :
    |w142498 (a₀ + t • a₁ + t ^ 2 • a₂ + t ^ 3 • a₃) - (w142498 a₀ + 2 * (t * (star a₀ ⬝ᵥ a₁)).re +
      (‖t‖ ^ 2 * w142498 a₁ + 2 * (t ^ 2 * (star a₀ ⬝ᵥ a₂)).re))| ≤ 8 * ‖t‖ ^ 3 * (w142498 a₀ + w142498 a₁ + w142498 a₂ + w142498 a₃) := by
  have key : w142498 (a₀ + t • a₁ + t ^ 2 • a₂ + t ^ 3 • a₃) - (w142498 a₀ + 2 * (t * (star a₀ ⬝ᵥ a₁)).re +
      (‖t‖ ^ 2 * w142498 a₁ + 2 * (t ^ 2 * (star a₀ ⬝ᵥ a₂)).re)) = ∑ i, (‖a₀ i + t * a₁ i + t ^ 2 * a₂ i + t ^ 3 * a₃ i‖ ^ 2 -
        (‖a₀ i‖ ^ 2 + 2 * (t * (star (a₀ i) * a₁ i)).re +
          (‖t‖ ^ 2 * ‖a₁ i‖ ^ 2 + 2 * (t ^ 2 * (star (a₀ i) * a₂ i)).re))) := by
    simp only [w142498, dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.star_apply, Finset.mul_sum,
      Complex.re_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [key]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum fun i _ => w362212 (a₀ i) (a₁ i) (a₂ i) (a₃ i) t ht).trans (le_of_eq ?_)
  simp only [w142498, ← Finset.mul_sum, Finset.sum_add_distrib]

private lemma w490744 {a b A B : ℝ} (ha : |a| ≤ A) (hb : |b| ≤ B) : |a * b| ≤ A * B := by
  rw [abs_mul]
  exact mul_le_mul ha hb (abs_nonneg _) ((abs_nonneg _).trans ha)

theorem w111409 {m K : ℝ} (hm : 0 < m) (hK : 0 ≤ K) : ∃ K' τ₀ : ℝ, 0 ≤ K' ∧ 0 < τ₀ ∧
    ∀ N₀ N₁ N₂ N₃ D₀ d₁ d₂ d₃ S τ : ℝ, 0 ≤ S → 0 ≤ τ → τ ≤ τ₀ → m ≤ D₀ → |N₀| ≤ K * S → |N₁| ≤ K * τ * S →
      |N₂| ≤ K * τ ^ 2 * S → |N₃| ≤ K * τ ^ 3 * S → |d₁| ≤ K * τ → |d₂| ≤ K * τ ^ 2 → |d₃| ≤ K * τ ^ 3 →
      0 < D₀ + d₁ + d₂ + d₃ ∧ |(N₀ + N₁ + N₂ + N₃) / (D₀ + d₁ + d₂ + d₃) - (N₀ / D₀ + (N₁ / D₀ - N₀ * d₁ / D₀ ^ 2) +
        (N₂ / D₀ - N₁ * d₁ / D₀ ^ 2 + N₀ * (d₁ ^ 2 / D₀ ^ 3 - d₂ / D₀ ^ 2)))| ≤ K' * τ ^ 3 * S := by
  refine ⟨K / m + 9 * K ^ 2 / m ^ 2 + 35 * K ^ 3 / m ^ 3 + 216 * K ^ 4 / m ^ 4, min 1 (m / (6 * K + 1)),
    by positivity, by positivity, ?_⟩
  intro N₀ N₁ N₂ N₃ D₀ d₁ d₂ d₃ S τ hS hτ w242663 hD hN₀ hN₁ hN₂ hN₃ hd₁ hd₂ hd₃
  have hτ1 : τ ≤ 1 := w242663.trans (min_le_left _ _)
  have w770460 : τ * (6 * K + 1) ≤ m := (le_div_iff₀ (by positivity)).1 (w242663.trans (min_le_right _ _))
  have w341762 : 0 < D₀ := hm.trans_le hD
  have hτ2 : τ ^ 2 ≤ τ := by nlinarith
  have w363802 : τ ^ 3 ≤ τ ^ 2 := by nlinarith [sq_nonneg τ]
  have w420190 : K * τ ^ 2 ≤ K * τ := mul_le_mul_of_nonneg_left hτ2 hK
  have w747148 : K * τ ^ 3 ≤ K * τ ^ 2 := mul_le_mul_of_nonneg_left w363802 hK
  have hS1 : K * τ * S ≤ K * S := by
    have := mul_le_mul_of_nonneg_left hτ1 hK
    nlinarith
  have hS2 : K * τ ^ 2 * S ≤ K * τ * S := mul_le_mul_of_nonneg_right w420190 hS
  have w578794 : K * τ ^ 3 * S ≤ K * τ ^ 2 * S := mul_le_mul_of_nonneg_right w747148 hS
  set δ := d₁ + d₂ + d₃ with w930953
  have hδ : |δ| ≤ 3 * K * τ := by
    have := abs_add_three d₁ d₂ d₃
    linarith
  have w841025 : |d₂ + d₃| ≤ 2 * K * τ ^ 2 := (abs_add_le _ _).trans (by linarith)
  have hδ1 : |δ + d₁| ≤ 4 * K * τ := (abs_add_le _ _).trans (by linarith)
  have w728815 : 3 * K * τ ≤ m / 2 := by nlinarith
  have w348293 : m / 2 ≤ D₀ + δ := by
    have := neg_abs_le δ
    linarith
  have w065424 : 0 < D₀ + δ := by linarith
  refine ⟨by simpa [w930953, add_assoc] using w065424, ?_⟩
  have hsum : D₀ + d₁ + d₂ + d₃ = D₀ + δ := by rw [w930953]; ring
  rw [hsum]
  have key : (N₀ + N₁ + N₂ + N₃) / (D₀ + δ) - (N₀ / D₀ + (N₁ / D₀ - N₀ * d₁ / D₀ ^ 2) +
      (N₂ / D₀ - N₁ * d₁ / D₀ ^ 2 + N₀ * (d₁ ^ 2 / D₀ ^ 3 - d₂ / D₀ ^ 2))) =
      N₃ / D₀ - (N₀ * d₃ + N₁ * (d₂ + d₃) + (N₂ + N₃) * δ) / D₀ ^ 2 +
        (N₀ * ((d₂ + d₃) * (δ + d₁)) + (N₁ + N₂ + N₃) * δ ^ 2) / D₀ ^ 3 -
        (N₀ + N₁ + N₂ + N₃) * δ ^ 3 / (D₀ ^ 3 * (D₀ + δ)) := by
    field_simp
    rw [w930953]
    ring
  rw [key]
  have w747348 : |N₃ / D₀| ≤ K * τ ^ 3 * S / m := by
    rw [abs_div, abs_of_pos w341762]
    exact div_le_div₀ ((abs_nonneg _).trans hN₃) hN₃ hm hD
  have e2 : |N₀ * d₃ + N₁ * (d₂ + d₃) + (N₂ + N₃) * δ| ≤ 9 * K ^ 2 * τ ^ 3 * S := by
    have h1 := w490744 hN₀ hd₃
    have h2 := w490744 hN₁ w841025
    have w261438 : |N₂ + N₃| ≤ 2 * K * τ ^ 2 * S := (abs_add_le _ _).trans (by linarith)
    have h3 := w490744 w261438 hδ
    have := abs_add_three (N₀ * d₃) (N₁ * (d₂ + d₃)) ((N₂ + N₃) * δ)
    have w087246 : K * S * (K * τ ^ 3) = K ^ 2 * τ ^ 3 * S := by ring
    have w105579 : K * τ * S * (2 * K * τ ^ 2) = 2 * (K ^ 2 * τ ^ 3 * S) := by ring
    have w358612 : 2 * K * τ ^ 2 * S * (3 * K * τ) = 6 * (K ^ 2 * τ ^ 3 * S) := by ring
    linarith
  have w583709 : |(N₀ * d₃ + N₁ * (d₂ + d₃) + (N₂ + N₃) * δ) / D₀ ^ 2| ≤ 9 * K ^ 2 * τ ^ 3 * S / m ^ 2 := by
    rw [abs_div, abs_of_pos (pow_pos w341762 2)]
    exact div_le_div₀ ((abs_nonneg _).trans e2) e2 (by positivity) (pow_le_pow_left₀ hm.le hD 2)
  have w694113 : |N₀ * ((d₂ + d₃) * (δ + d₁)) + (N₁ + N₂ + N₃) * δ ^ 2| ≤ 35 * K ^ 3 * τ ^ 3 * S := by
    have h1 := w490744 hN₀ (w490744 w841025 hδ1)
    have w888754 : |N₁ + N₂ + N₃| ≤ 3 * K * τ * S := (abs_add_three _ _ _).trans (by linarith)
    have hδ2 : |δ ^ 2| ≤ (3 * K * τ) ^ 2 := by
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) hδ 2
    have h2 := w490744 w888754 hδ2
    have := abs_add_le (N₀ * ((d₂ + d₃) * (δ + d₁))) ((N₁ + N₂ + N₃) * δ ^ 2)
    have w087246 : K * S * (2 * K * τ ^ 2 * (4 * K * τ)) = 8 * (K ^ 3 * τ ^ 3 * S) := by ring
    have w105579 : 3 * K * τ * S * (3 * K * τ) ^ 2 = 27 * (K ^ 3 * τ ^ 3 * S) := by ring
    linarith
  have w462446 : |(N₀ * ((d₂ + d₃) * (δ + d₁)) + (N₁ + N₂ + N₃) * δ ^ 2) / D₀ ^ 3| ≤ 35 * K ^ 3 * τ ^ 3 * S / m ^ 3 := by
    rw [abs_div, abs_of_pos (pow_pos w341762 3)]
    exact div_le_div₀ ((abs_nonneg _).trans w694113) w694113 (by positivity) (pow_le_pow_left₀ hm.le hD 3)
  have w033666 : |(N₀ + N₁ + N₂ + N₃) * δ ^ 3| ≤ 108 * K ^ 4 * τ ^ 3 * S := by
    have hN : |N₀ + N₁ + N₂ + N₃| ≤ 4 * K * S := by
      have := abs_add_three (N₀ + N₁) N₂ N₃
      have := abs_add_le N₀ N₁
      linarith
    have w174466 : |δ ^ 3| ≤ (3 * K * τ) ^ 3 := by
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) hδ 3
    have := w490744 hN w174466
    have q : 4 * K * S * (3 * K * τ) ^ 3 = 108 * K ^ 4 * τ ^ 3 * S := by ring
    linarith
  have w810668 : |(N₀ + N₁ + N₂ + N₃) * δ ^ 3 / (D₀ ^ 3 * (D₀ + δ))| ≤ 216 * K ^ 4 * τ ^ 3 * S / m ^ 4 := by
    rw [abs_div, abs_of_pos (mul_pos (pow_pos w341762 3) w065424)]
    have hden : m ^ 4 / 2 ≤ D₀ ^ 3 * (D₀ + δ) := by
      have := pow_le_pow_left₀ hm.le hD 3
      have h := mul_le_mul this w348293 (by positivity) (pow_pos w341762 3).le
      calc m ^ 4 / 2 = m ^ 3 * (m / 2) := by ring
        _ ≤ _ := h
    calc _ ≤ 108 * K ^ 4 * τ ^ 3 * S / (m ^ 4 / 2) := div_le_div₀ ((abs_nonneg _).trans w033666) w033666 (by positivity) hden
      _ = 216 * K ^ 4 * τ ^ 3 * S / m ^ 4 := by field_simp; ring
  have hK' : (K / m + 9 * K ^ 2 / m ^ 2 + 35 * K ^ 3 / m ^ 3 + 216 * K ^ 4 / m ^ 4) * τ ^ 3 * S =
      K * τ ^ 3 * S / m + 9 * K ^ 2 * τ ^ 3 * S / m ^ 2 + 35 * K ^ 3 * τ ^ 3 * S / m ^ 3 +
        216 * K ^ 4 * τ ^ 3 * S / m ^ 4 := by ring
  rw [hK']
  have t1 := abs_sub (N₃ / D₀ - (N₀ * d₃ + N₁ * (d₂ + d₃) + (N₂ + N₃) * δ) / D₀ ^ 2 +
        (N₀ * ((d₂ + d₃) * (δ + d₁)) + (N₁ + N₂ + N₃) * δ ^ 2) / D₀ ^ 3)
      ((N₀ + N₁ + N₂ + N₃) * δ ^ 3 / (D₀ ^ 3 * (D₀ + δ)))
  have t2 := abs_add_le (N₃ / D₀ - (N₀ * d₃ + N₁ * (d₂ + d₃) + (N₂ + N₃) * δ) / D₀ ^ 2)
      ((N₀ * ((d₂ + d₃) * (δ + d₁)) + (N₁ + N₂ + N₃) * δ ^ 2) / D₀ ^ 3)
  have w823203 := abs_sub (N₃ / D₀) ((N₀ * d₃ + N₁ * (d₂ + d₃) + (N₂ + N₃) * δ) / D₀ ^ 2)
  linarith

end w439130.w772194.w770340
