module
public import P.M46548

@[expose] public section

namespace w387988

open WeierstrassCurve

variable {p : ℕ} [Fact p.Prime]

private lemma w104137 {a b : ℚ_[p]} (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) : ‖a + b‖ < 1 :=
  (Padic.nonarchimedean a b).trans_lt (max_lt ha hb)

private lemma w559984 {a b : ℚ_[p]} (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) : ‖a - b‖ < 1 :=
  sub_eq_add_neg a b ▸ w104137 ha (by rwa [norm_neg])

private lemma w428359 {a b : ℚ_[p]} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ < 1) : ‖a * b‖ < 1 := by
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg b) ha).trans_lt hb

private lemma w914966 {a b : ℚ_[p]} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) : ‖a * b‖ ≤ 1 := by
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg b) ha).trans hb

private lemma v728721 (n : ℕ) : ‖(n : ℚ_[p])‖ ≤ 1 := by
  simpa using Padic.norm_int_le_one (p := p) n

private lemma w025813 {a : ℚ_[p]} (ha : ‖a‖ < 1) : ‖a ^ 2‖ < 1 := by
  rw [norm_pow]
  exact pow_lt_one₀ (norm_nonneg a) ha two_ne_zero

private lemma w026987 (W : WeierstrassCurve ℤ_[p]) (x y : ℚ_[p]) :
    (W.baseChange ℚ_[p]).toAffine.Equation x y ↔
      y ^ 2 + W.a₁ * x * y + W.a₃ * y = x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆ := by
  simp [Affine.equation_iff, baseChange, PadicInt.algebraMap_apply]

theorem w157266 : w754216 := by
  intro p _ W x₀ y₀ x y h₀ h hs hX
  rw [w026987] at h₀ h
  obtain ⟨hx₀, w298432, w644548⟩ := hs
  have h₁ : ‖(W.a₁ : ℚ_[p])‖ ≤ 1 := W.a₁.norm_le_one
  have h₂ : ‖(W.a₂ : ℚ_[p])‖ ≤ 1 := W.a₂.norm_le_one
  have hA : ‖(W.a₂ : ℚ_[p]) + 3 * x₀‖ ≤ 1 :=
    (Padic.nonarchimedean _ _).trans (max_le h₂ (w914966 (v728721 3) hx₀))
  have hc : ‖(W.a₁ : ℚ_[p]) * (x - x₀) + (2 * y₀ + W.a₁ * x₀ + W.a₃)‖ < 1 :=
    w104137 (w428359 h₁ hX) w298432
  have hY : ‖y - y₀‖ < 1 := by
    by_contra hY
    replace hY := not_lt.1 hY
    have hsum : ‖y - y₀ + (W.a₁ * (x - x₀) + (2 * y₀ + W.a₁ * x₀ + W.a₃))‖ = ‖y - y₀‖ := by
      rw [Padic.add_eq_max_of_ne (hc.trans_le hY).ne', max_eq_left (hc.trans_le hY).le]
    have hrhs : ‖(x - x₀) * ((x - x₀) ^ 2 + (W.a₂ + 3 * x₀) * (x - x₀) -
        (W.a₁ * y₀ - (3 * x₀ ^ 2 + 2 * W.a₂ * x₀ + W.a₄)))‖ < 1 := by
      rw [mul_comm]
      exact w428359
        (w559984 (w104137 (w025813 hX) (w428359 hA hX)) w644548).le hX
    have hlhs : (y - y₀) * (y - y₀ + (W.a₁ * (x - x₀) + (2 * y₀ + W.a₁ * x₀ + W.a₃))) =
        (x - x₀) * ((x - x₀) ^ 2 + (W.a₂ + 3 * x₀) * (x - x₀) -
          (W.a₁ * y₀ - (3 * x₀ ^ 2 + 2 * W.a₂ * x₀ + W.a₄))) := by
      linear_combination h - h₀
    rw [← hlhs, norm_mul, hsum] at hrhs
    nlinarith
  refine ⟨?_, ?_, ?_⟩
  · rw [← sub_add_cancel x x₀]
    exact (Padic.nonarchimedean _ _).trans (max_le hX.le hx₀)
  · rw [show 2 * y + W.a₁ * x + W.a₃ =
        (2 * y₀ + W.a₁ * x₀ + W.a₃) + (2 * (y - y₀) + W.a₁ * (x - x₀)) by ring]
    exact w104137 w298432
      (w104137 (w428359 (v728721 2) hY) (w428359 h₁ hX))
  · rw [show W.a₁ * y - (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄) =
        (W.a₁ * y₀ - (3 * x₀ ^ 2 + 2 * W.a₂ * x₀ + W.a₄)) + (W.a₁ * (y - y₀) -
          2 * ((W.a₂ + 3 * x₀) * (x - x₀)) - 3 * (x - x₀) ^ 2) by ring]
    refine w104137 w644548 (w559984 (w559984 (w428359 h₁ hY) ?_) ?_)
    · exact w428359 (v728721 2) (w428359 hA hX)
    · exact w428359 (v728721 3) (w025813 hX)

end w387988
