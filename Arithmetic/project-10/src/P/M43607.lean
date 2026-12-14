module

public import P.M46548

@[expose] public section

namespace w387988

open WeierstrassCurve

variable {p : ℕ} [Fact p.Prime]

private theorem v329545 {a b : ℚ_[p]} {r : ℝ} (ha : ‖a‖ ≤ r) (hb : ‖b‖ ≤ r) :
    ‖a + b‖ ≤ r :=
  (IsUltrametricDist.norm_add_le_max a b).trans (max_le ha hb)

private theorem v571855 {a b : ℚ_[p]} {r : ℝ} (ha : ‖a‖ ≤ r) (hb : ‖b‖ ≤ r) :
    ‖a - b‖ ≤ r := by
  rw [sub_eq_add_neg]
  exact v329545 ha (by rwa [norm_neg])

private theorem w041213 {a b : ℚ_[p]} {r : ℝ} (ha : ‖a‖ < r) (hb : ‖b‖ < r) :
    ‖a + b‖ < r :=
  (IsUltrametricDist.norm_add_le_max a b).trans_lt (max_lt ha hb)

private theorem w103791 {a b : ℚ_[p]} {r : ℝ} (ha : ‖a‖ < r) (hb : ‖b‖ < r) :
    ‖a - b‖ < r := by
  rw [sub_eq_add_neg]
  exact w041213 ha (by rwa [norm_neg])

private theorem w428359 {a b : ℚ_[p]} (ha : ‖a‖ < 1) (hb : ‖b‖ ≤ 1) : ‖a * b‖ < 1 := by
  rw [norm_mul]
  exact (mul_le_of_le_one_right (norm_nonneg a) hb).trans_lt ha

private theorem w318141 {a : ℤ_[p]} (ha : (p : ℤ_[p]) ^ 1 ∣ a) : ‖(a : ℚ_[p])‖ < 1 := by
  rwa [PadicInt.padic_norm_e_of_padicInt, PadicInt.norm_lt_one_iff_dvd, ← pow_one (p : ℤ_[p])]

theorem w384374 : w359625 := by
  intro p _ W x y hW he ⟨hx, hF, hG⟩
  obtain ⟨h₁, h₂, h₃, h₄, h₆⟩ := hW
  replace h₁ := w318141 h₁
  replace h₂ := w318141 h₂
  replace h₃ := w318141 h₃
  replace h₄ := w318141 h₄
  replace h₆ := w318141 h₆
  rw [Affine.equation_iff] at he
  simp only [baseChange, map_a₁, map_a₂, map_a₃, map_a₄, map_a₆, PadicInt.algebraMap_apply] at he
  have hy2 : y ^ 2 = x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆ - W.a₁ * x * y - W.a₃ * y := by
    linear_combination he
  have hxn : ∀ n : ℕ, ‖x ^ n‖ ≤ 1 := fun n => by
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg x) hx
  have hy : ‖y‖ ≤ 1 := by
    by_contra! hy
    have hle : ∀ a : ℚ_[p], ‖a‖ ≤ 1 → ‖a‖ ≤ ‖y‖ := fun a ha => ha.trans hy.le
    have hsq : ‖y ^ 2‖ ≤ ‖y‖ := by
      rw [hy2]
      refine v571855 (v571855 (v329545 (v329545
        (v329545 (hle _ (hxn 3)) (hle _ (w428359 h₂ (hxn 2)).le))
        (hle _ (w428359 h₄ hx).le)) (hle _ h₆.le)) ?_) ?_
      · rw [norm_mul]
        exact mul_le_of_le_one_left (norm_nonneg y) (w428359 h₁ hx).le
      · rw [norm_mul]
        exact mul_le_of_le_one_left (norm_nonneg y) h₃.le
    rw [norm_pow] at hsq
    nlinarith
  have hx1 : ‖x‖ < 1 := by
    by_contra! hx1
    have hxe : ‖x‖ = 1 := le_antisymm hx hx1
    have hd : ‖x ^ 3 - y ^ 2‖ < 1 := by
      rw [show x ^ 3 - y ^ 2 = W.a₁ * x * y + W.a₃ * y - W.a₂ * x ^ 2 - W.a₄ * x - W.a₆ by
        linear_combination -he]
      exact w103791 (w103791 (w103791 (w041213
        (w428359 (w428359 h₁ hx) hy) (w428359 h₃ hy))
        (w428359 h₂ (hxn 2))) (w428359 h₄ hx)) h₆
    have hy1 : 1 ≤ ‖y‖ := by
      by_contra! hy1
      have h := w041213 hd (w428359 hy1 hy)
      rw [← pow_two, sub_add_cancel, norm_pow, hxe, one_pow] at h
      exact h.false
    have h2 : ‖(2 : ℚ_[p])‖ < 1 := by
      have h : ‖2 * y‖ < 1 := by
        rw [show 2 * y = 2 * y + W.a₁ * x + W.a₃ - W.a₁ * x - W.a₃ by ring]
        exact w103791 (w103791 hF (w428359 h₁ hx)) h₃
      rw [norm_mul] at h
      nlinarith [norm_nonneg (2 : ℚ_[p])]
    have h3 : ‖(3 : ℚ_[p])‖ < 1 := by
      have h : ‖3 * x ^ 2‖ < 1 := by
        rw [show 3 * x ^ 2 = W.a₁ * y - 2 * W.a₂ * x - W.a₄ -
          (W.a₁ * y - (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄)) by ring]
        exact w103791 (w103791 (w103791 (w428359 h₁ hy)
          (w428359 (w428359 h2 h₂.le) hx)) h₄) hG
      rwa [norm_mul, norm_pow, hxe, one_pow, mul_one] at h
    have h := w103791 h3 h2
    norm_num at h
  refine ⟨hx1, ?_⟩
  have hx3 : ‖x ^ 3‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg x) hx1 three_ne_zero
  have hsq : ‖y ^ 2‖ < 1 := by
    rw [hy2]
    exact w103791 (w103791 (w041213 (w041213
      (w041213 hx3 (w428359 h₂ (hxn 2))) (w428359 h₄ hx)) h₆)
      (w428359 (w428359 h₁ hx) hy)) (w428359 h₃ hy)
  rw [norm_pow] at hsq
  nlinarith [norm_nonneg y]

end w387988
