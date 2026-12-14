module

public import P.M59607

@[expose] public section

namespace w387988

private lemma w318932 {p x y : ℤ} (hp : Prime p)
    (hN : x ^ 2 + y ^ 2 = p ^ 2) (hy : p ∣ y) : ∃ k l : ℤ, x = p * k ∧ y = p * l ∧ k ^ 2 + l ^ 2 = 1 := by
  have hx2 : p ∣ x ^ 2 := by
    have : x ^ 2 = p ^ 2 - y ^ 2 := by linear_combination hN
    rw [this]
    exact dvd_sub (dvd_pow_self p two_ne_zero) (dvd_pow hy two_ne_zero)
  obtain ⟨k, hk⟩ := hp.dvd_of_dvd_pow hx2
  obtain ⟨l, hl⟩ := hy
  refine ⟨k, l, hk, hl, ?_⟩
  have hp0 : p ^ 2 ≠ 0 := pow_ne_zero 2 hp.ne_zero
  apply mul_left_cancel₀ hp0
  rw [hk, hl] at hN
  linear_combination hN

private lemma w293712 {p x y : ℤ} (hp : Prime p)
    (hN : x ^ 2 - x * y + y ^ 2 = p ^ 2) (hy : p ∣ y) :
    ∃ k l : ℤ, x = p * k ∧ y = p * l ∧ k ^ 2 - k * l + l ^ 2 = 1 := by
  have hx2 : p ∣ x ^ 2 := by
    have : x ^ 2 = p ^ 2 + x * y - y ^ 2 := by linear_combination hN
    rw [this]
    exact dvd_sub (dvd_add (dvd_pow_self p two_ne_zero) (dvd_mul_of_dvd_right hy x))
      (dvd_pow hy two_ne_zero)
  obtain ⟨k, hk⟩ := hp.dvd_of_dvd_pow hx2
  obtain ⟨l, hl⟩ := hy
  refine ⟨k, l, hk, hl, ?_⟩
  have hp0 : p ^ 2 ≠ 0 := pow_ne_zero 2 hp.ne_zero
  apply mul_left_cancel₀ hp0
  rw [hk, hl] at hN
  linear_combination hN

private lemma w329868 {K : Type} [Field K] {θ : K} (hθ : θ ^ 2 + 1 = 0)
    {k l : ℤ} (h : k ^ 2 + l ^ 2 = 1) : ((k : K) + l * θ) ^ 4 = 1 := by
  have w578897 : -1 ≤ k := by nlinarith [sq_nonneg l]
  have w053627 : k ≤ 1 := by nlinarith [sq_nonneg l]
  have w239942 : -1 ≤ l := by nlinarith [sq_nonneg k]
  have w667311 : l ≤ 1 := by nlinarith [sq_nonneg k]
  interval_cases k <;> interval_cases l <;>
    first
    | (norm_num at h; done)
    | (push_cast; linear_combination)
    | (push_cast; linear_combination (θ ^ 2 - 1) * hθ)

private lemma w797754 {K : Type} [Field K] {θ : K} (hθ : θ ^ 2 + θ + 1 = 0)
    {k l : ℤ} (h : k ^ 2 - k * l + l ^ 2 = 1) : ((k : K) + l * θ) ^ 6 = 1 := by
  have w578897 : -1 ≤ k := by nlinarith [sq_nonneg (2 * l - k), sq_nonneg (2 * k - l)]
  have w053627 : k ≤ 1 := by nlinarith [sq_nonneg (2 * l - k), sq_nonneg (2 * k - l)]
  have w239942 : -1 ≤ l := by nlinarith [sq_nonneg (2 * l - k), sq_nonneg (2 * k - l)]
  have w667311 : l ≤ 1 := by nlinarith [sq_nonneg (2 * l - k), sq_nonneg (2 * k - l)]
  interval_cases k <;> interval_cases l <;>
    first
    | (norm_num at h; done)
    | (push_cast; linear_combination)
    | (push_cast; linear_combination (θ ^ 4 - θ ^ 3 + θ - 1) * hθ)
    | (push_cast; linear_combination (θ ^ 4 + 5 * θ ^ 3 + 9 * θ ^ 2 + 6 * θ) * hθ)

private lemma w781618 {K : Type} [Field K] {z w965372 w u u' P Q : K} {n : ℕ}
    (hz : z * w965372 = P) (hP : P ≠ 0) (hu : u * Q = z ^ n) (hu' : u' * Q = w ^ n)
    (hQ : Q ^ 2 = P ^ n) (h : w965372 ^ n * w ^ n = P ^ n ∨ z ^ n * w ^ n = P ^ n) :
    u' = u ∨ u' * u = 1 := by
  have w773064 : P ^ n ≠ 0 := pow_ne_zero n hP
  have w307765 : Q ≠ 0 := by
    rintro rfl
    exact w773064 (by rw [← hQ]; ring)
  rcases h with h | h
  · left
    have hzb : w965372 ≠ 0 := by
      rintro rfl
      exact hP (by rw [← hz]; ring)
    apply mul_right_cancel₀ (mul_ne_zero w307765 (pow_ne_zero n hzb))
    calc u' * (Q * w965372 ^ n) = w965372 ^ n * w ^ n := by rw [← hu']; ring
      _ = (z * w965372) ^ n := by rw [h, hz]
      _ = u * (Q * w965372 ^ n) := by rw [mul_pow, ← hu];    ring
  · right
    apply mul_right_cancel₀ (pow_ne_zero 2 w307765)
    calc u' * u * Q ^ 2 = z ^ n * w ^ n := by rw [← hu, ← hu']; ring
      _ = 1 * Q ^ 2 := by rw [h, hQ, one_mul]

private lemma w104072 {K : Type} [Field K] {p : ℕ} (hp : p.Prime) {θ : K}
    (hθ : θ ^ 2 + 1 = 0) {a b c d : ℤ} (hab : a ^ 2 + b ^ 2 = p) (hcd : c ^ 2 + d ^ 2 = p) :
    ((a : K) - b * θ) ^ 4 * ((c : K) + d * θ) ^ 4 = (p : K) ^ 4 ∨
      ((a : K) + b * θ) ^ 4 * ((c : K) + d * θ) ^ 4 = (p : K) ^ 4 := by
  have w903077 : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have w294601 : (a * d - b * c) * (a * d + b * c) = p * (d ^ 2 - b ^ 2) := by
    linear_combination d ^ 2 * hab - b ^ 2 * hcd
  rcases w903077.dvd_or_dvd (w294601 ▸ dvd_mul_right (p : ℤ) _) with h | h
  · left
    have hN : (a * c + b * d) ^ 2 + (a * d - b * c) ^ 2 = (p : ℤ) ^ 2 := by
      linear_combination (c ^ 2 + d ^ 2) * hab + (p : ℤ) * hcd
    obtain ⟨k, l, hk, hl, w794563⟩ := w318932 w903077 hN h
    have e : ((a : K) - b * θ) * ((c : K) + d * θ) = (p : K) * ((k : K) + l * θ) := by
      have hk' : ((a * c + b * d : ℤ) : K) = ((p * k : ℤ) : K) := by rw [hk]
      have hl' : ((a * d - b * c : ℤ) : K) = ((p * l : ℤ) : K) := by rw [hl]
      push_cast at hk' hl'
      linear_combination (-(b : K) * d) * hθ + hk' + θ * hl'
    rw [← mul_pow, e, mul_pow, w329868 hθ w794563, mul_one]
  · right
    have hN : (a * c - b * d) ^ 2 + (a * d + b * c) ^ 2 = (p : ℤ) ^ 2 := by
      linear_combination (c ^ 2 + d ^ 2) * hab + (p : ℤ) * hcd
    obtain ⟨k, l, hk, hl, w794563⟩ := w318932 w903077 hN h
    have e : ((a : K) + b * θ) * ((c : K) + d * θ) = (p : K) * ((k : K) + l * θ) := by
      have hk' : ((a * c - b * d : ℤ) : K) = ((p * k : ℤ) : K) := by rw [hk]
      have hl' : ((a * d + b * c : ℤ) : K) = ((p * l : ℤ) : K) := by rw [hl]
      push_cast at hk' hl'
      linear_combination ((b : K) * d) * hθ + hk' + θ * hl'
    rw [← mul_pow, e, mul_pow, w329868 hθ w794563, mul_one]

private lemma w347454 {K : Type} [Field K] {p : ℕ} (hp : p.Prime) {θ : K}
    (hθ : θ ^ 2 + θ + 1 = 0) {a b c d : ℤ} (hab : a ^ 2 - a * b + b ^ 2 = p)
    (hcd : c ^ 2 - c * d + d ^ 2 = p) :
    ((a : K) - b - b * θ) ^ 6 * ((c : K) + d * θ) ^ 6 = (p : K) ^ 6 ∨
      ((a : K) + b * θ) ^ 6 * ((c : K) + d * θ) ^ 6 = (p : K) ^ 6 := by
  have w903077 : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have w294601 : (a * d - b * c) * (a * d + b * c - b * d) = p * (d ^ 2 - b ^ 2) := by
    linear_combination d ^ 2 * hab - b ^ 2 * hcd
  rcases w903077.dvd_or_dvd (w294601 ▸ dvd_mul_right (p : ℤ) _) with h | h
  · left
    have hN : (a * c - b * c + b * d) ^ 2 - (a * c - b * c + b * d) * (a * d - b * c) +
        (a * d - b * c) ^ 2 = (p : ℤ) ^ 2 := by
      linear_combination (c ^ 2 - c * d + d ^ 2) * hab + (p : ℤ) * hcd
    obtain ⟨k, l, hk, hl, w794563⟩ := w293712 w903077 hN h
    have e : ((a : K) - b - b * θ) * ((c : K) + d * θ) = (p : K) * ((k : K) + l * θ) := by
      have hk' : ((a * c - b * c + b * d : ℤ) : K) = ((p * k : ℤ) : K) := by rw [hk]
      have hl' : ((a * d - b * c : ℤ) : K) = ((p * l : ℤ) : K) := by rw [hl]
      push_cast at hk' hl'
      linear_combination (-(b : K) * d) * hθ + hk' + θ * hl'
    rw [← mul_pow, e, mul_pow, w797754 hθ w794563, mul_one]
  · right
    have hN : (a * c - b * d) ^ 2 - (a * c - b * d) * (a * d + b * c - b * d) +
        (a * d + b * c - b * d) ^ 2 = (p : ℤ) ^ 2 := by
      linear_combination (c ^ 2 - c * d + d ^ 2) * hab + (p : ℤ) * hcd
    obtain ⟨k, l, hk, hl, w794563⟩ := w293712 w903077 hN h
    have e : ((a : K) + b * θ) * ((c : K) + d * θ) = (p : K) * ((k : K) + l * θ) := by
      have hk' : ((a * c - b * d : ℤ) : K) = ((p * k : ℤ) : K) := by rw [hk]
      have hl' : ((a * d + b * c - b * d : ℤ) : K) = ((p * l : ℤ) : K) := by rw [hl]
      push_cast at hk' hl'
      linear_combination ((b : K) * d) * hθ + hk' + θ * hl'
    rw [← mul_pow, e, mul_pow, w797754 hθ w794563, mul_one]

theorem w364336 : w420151 := by
  intro K _ _ p j₀ u u' hp hu hu'
  have hp0 : (p : K) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  rcases hu with ⟨a, b, θ, ⟨hj, hθ, hab, hu⟩ | ⟨hj, hθ, hab, hu⟩⟩ <;>
    rcases hu' with ⟨c, d, θ', ⟨hj', w425588, hcd, hu'⟩ | ⟨hj', w425588, hcd, hu'⟩⟩ <;>
    try (exfalso; omega)
  · obtain ⟨d₁, w407905, hw⟩ : ∃ d₁ : ℤ, c ^ 2 + d₁ ^ 2 = p ∧ (c : K) + d * θ' = c + d₁ * θ := by
      have : (θ' - θ) * (θ' + θ) = 0 := by linear_combination w425588 - hθ
      rcases mul_eq_zero.mp this with h | h
      · exact ⟨d, hcd, by rw [sub_eq_zero.mp h]⟩
      · refine ⟨-d, by linear_combination hcd, ?_⟩
        push_cast
        linear_combination d * h
    rw [hw] at hu'
    have hz : ((a : K) + b * θ) * ((a : K) - b * θ) = p := by
      have hab' : ((a : K)) ^ 2 + (b : K) ^ 2 = p := by exact_mod_cast hab
      linear_combination hab' - (b : K) ^ 2 * hθ
    refine w781618 hz hp0 hu hu' (by ring) ?_
    exact w104072 hp hθ hab w407905
  · obtain ⟨c₁, d₁, w407905, hw⟩ : ∃ c₁ d₁ : ℤ, c₁ ^ 2 - c₁ * d₁ + d₁ ^ 2 = p ∧
        (c : K) + d * θ' = c₁ + d₁ * θ := by
      have : (θ' - θ) * (θ' + θ + 1) = 0 := by linear_combination w425588 - hθ
      rcases mul_eq_zero.mp this with h | h
      · exact ⟨c, d, hcd, by rw [sub_eq_zero.mp h]⟩
      · refine ⟨c - d, -d, by linear_combination hcd, ?_⟩
        push_cast
        linear_combination d * h
    rw [hw] at hu'
    have hz : ((a : K) + b * θ) * ((a : K) - b - b * θ) = p := by
      have hab' : (a : K) ^ 2 - a * b + (b : K) ^ 2 = p := by exact_mod_cast hab
      linear_combination hab' - (b : K) ^ 2 * hθ
    refine w781618 hz hp0 hu hu' (by ring) ?_
    exact w347454 hp hθ hab w407905

end w387988
