module
public import P.M17592

public section

namespace w387988

open WeierstrassCurve WeierstrassCurve.Affine Polynomial
open scoped WithZero

variable {K : Type} [Field K] {v : Valuation K ℤᵐ⁰}

private lemma w607474 {y : K} (h : v (y ^ 2) < 1) : v y < 1 := by
  by_contra hy
  push Not at hy
  rw [map_pow] at h
  exact absurd (one_le_pow₀ hy) (not_le.mpr h)

private lemma w064114 {A B x y x₃ y₃ : K} (h3 : v 3 = 1) (hA : v A ≤ 1)
    (e : y ^ 2 = x ^ 3 + A * x + B) (e₃ : y₃ ^ 2 = x₃ ^ 3 + A * x₃ + B)
    (hx₃ : v x₃ ≤ 1) (w731926 : v y₃ < 1) (hd₃ : v (3 * x₃ ^ 2 + A) < 1)
    (n : ¬ (v x ≤ 1 ∧ v y < 1 ∧ v (3 * x ^ 2 + A) < 1)) : 1 ≤ v (x₃ - x) := by
  by_contra hlt
  push Not at hlt
  have hx : v x ≤ 1 := by
    have : x = x₃ - (x₃ - x) := by ring
    rw [this]
    exact v.map_sub_le hx₃ hlt.le
  have hq : v (x ^ 2 + x * x₃ + x₃ ^ 2 + A) ≤ 1 := by
    refine v.map_add_le (v.map_add_le (v.map_add_le ?_ ?_) ?_) hA
    · rw [map_pow]; exact pow_le_one₀ zero_le hx
    · rw [map_mul]; exact mul_le_one' hx hx₃
    · rw [map_pow]; exact pow_le_one₀ zero_le hx₃
  have hy : v y < 1 := by
    apply w607474
    have : y ^ 2 = y₃ ^ 2 + -((x₃ - x) * (x ^ 2 + x * x₃ + x₃ ^ 2 + A)) := by
      linear_combination e - e₃
    rw [this]
    refine v.map_add_lt ?_ ?_
    · rw [map_pow]; exact pow_lt_one₀ zero_le w731926 two_ne_zero
    · rw [Valuation.map_neg, map_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_right' hq) hlt
  have hd : v (3 * x ^ 2 + A) < 1 := by
    have : 3 * x ^ 2 + A = (3 * x₃ ^ 2 + A) + -(3 * (x₃ - x) * (x + x₃)) := by ring
    rw [this]
    refine v.map_add_lt hd₃ ?_
    rw [Valuation.map_neg, map_mul, map_mul, h3, one_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' (v.map_add_le hx hx₃)) hlt
  exact n ⟨hx, hy, hd⟩

private lemma w578052 {A B x₁ y₁ x₂ y₂ x₃ y₃ ℓ : K} (h2 : v 2 = 1) (h3 : v 3 = 1)
    (hA : v A ≤ 1) (e₁ : y₁ ^ 2 = x₁ ^ 3 + A * x₁ + B) (e₂ : y₂ ^ 2 = x₂ ^ 3 + A * x₂ + B)
    (e₃ : y₃ ^ 2 = x₃ ^ 3 + A * x₃ + B) (hs : ℓ ^ 2 = x₁ + x₂ + x₃)
    (ht : 3 * x₃ ^ 2 + A - 2 * ℓ * y₃ = (x₃ - x₁) * (x₃ - x₂))
    (n₁ : ¬ (v x₁ ≤ 1 ∧ v y₁ < 1 ∧ v (3 * x₁ ^ 2 + A) < 1))
    (n₂ : ¬ (v x₂ ≤ 1 ∧ v y₂ < 1 ∧ v (3 * x₂ ^ 2 + A) < 1)) :
    ¬ (v x₃ ≤ 1 ∧ v y₃ < 1 ∧ v (3 * x₃ ^ 2 + A) < 1) := by
  rintro ⟨hx₃, w731926, hd₃⟩
  have ha := w064114 h3 hA e₁ e₃ hx₃ w731926 hd₃ n₁
  have hb := w064114 h3 hA e₂ e₃ hx₃ w731926 hd₃ n₂
  set p := v (x₃ - x₁) * v (x₃ - x₂)
  have hp1 : 1 ≤ p := one_le_mul ha hb
  have hℓ : v ℓ ^ 2 ≤ p := by
    have : ℓ ^ 2 = 3 * x₃ + -(x₃ - x₁) + -(x₃ - x₂) := by rw [hs]; ring
    rw [← map_pow, this]
    refine v.map_add_le (v.map_add_le ?_ ?_) ?_
    · rw [map_mul, h3, one_mul]; exact hx₃.trans hp1
    · rw [Valuation.map_neg]; exact le_mul_of_one_le_right' hb
    · rw [Valuation.map_neg]; exact le_mul_of_one_le_left' ha
  have hpy : p ≤ v ℓ * v y₃ := by
    by_contra hlt
    push Not at hlt
    have : v ((x₃ - x₁) * (x₃ - x₂)) < p := by
      rw [← ht]
      refine v.map_sub_lt (hd₃.trans_le hp1) ?_
      rw [map_mul, map_mul, h2, one_mul]
      exact hlt
    rw [map_mul] at this
    exact lt_irrefl _ this
  have hsq : p * p ≤ p * v y₃ ^ 2 := by
    calc p * p ≤ (v ℓ * v y₃) * (v ℓ * v y₃) := mul_le_mul' hpy hpy
      _ = v ℓ ^ 2 * v y₃ ^ 2 := by rw [← mul_pow, sq]
      _ ≤ p * v y₃ ^ 2 := mul_le_mul' hℓ le_rfl
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp1
  have h1 : p ≤ v y₃ ^ 2 := (mul_le_mul_iff_right₀ hp0).mp hsq
  exact absurd (hp1.trans h1) (not_le.mpr (pow_lt_one₀ zero_le w731926 two_ne_zero))

private lemma w842251 {A B : K} {P : (w563940 A B).toAffine.Point}
    (hP : ¬ w829429 v P) : ¬ w829429 v (-P) := by
  rcases P with _ | ⟨x, y, h⟩
  · exact hP
  · rw [Point.neg_some]
    simpa [w829429, w563940, Valuation.map_neg] using hP

private lemma w412557 [DecidableEq K] {A B : K} (h2 : v 2 = 1) (h3 : v 3 = 1)
    (hA : v A ≤ 1) {P Q : (w563940 A B).toAffine.Point} (hP : ¬ w829429 v P)
    (hQ : ¬ w829429 v Q) : ¬ w829429 v (P + Q) := by
  rcases P with _ | ⟨x₁, y₁, h₁⟩
  · change ¬ w829429 v (0 + _)
    rwa [zero_add]
  rcases Q with _ | ⟨x₂, y₂, h₂⟩
  · change ¬ w829429 v (_ + 0)
    rwa [add_zero]
  by_cases hxy : x₁ = x₂ ∧ y₁ = (w563940 A B).toAffine.negY x₂ y₂
  · rw [Point.add_of_Y_eq hxy.1 hxy.2]
    exact id
  rw [Point.add_some hxy]
  have hd := congrArg (Polynomial.eval ((w563940 A B).toAffine.addX x₁ x₂
    ((w563940 A B).toAffine.slope x₁ x₂ y₁ y₂)))
    (derivative_addPolynomial_slope h₁.1 h₂.1 hxy)
  have e₃ := equation_negAdd h₁.1 h₂.1 hxy
  have e₁ := h₁.1
  have e₂ := h₂.1
  rw [addPolynomial_eq] at hd
  rw [equation_iff] at e₁ e₂ e₃
  simp only [w829429] at hP hQ ⊢
  generalize (w563940 A B).toAffine.slope x₁ x₂ y₁ y₂ = ℓ at hd e₃ ⊢
  simp only [addY, negY, negAddY, addX, w563940, zero_mul, sub_zero,
    add_zero, Valuation.map_neg] at e₁ e₂ e₃ ⊢
  simp [Cubic.toPoly, w563940, derivative_pow] at hd
  exact w578052 (ℓ := ℓ) h2 h3 hA e₁ e₂ e₃ (by ring) (by linear_combination -hd)
    hP hQ

theorem w939555 : w235039 := by
  intro K _ _ v A B h2 h3 hA _ P Q hP hQ
  rw [sub_eq_add_neg]
  exact w412557 h2 h3 hA hP (w842251 hQ)

end w387988
