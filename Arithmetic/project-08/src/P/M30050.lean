module
public import P.M95243

@[expose] public section

namespace w439130.v262029.v131027

open w387988 IsDedekindDomain NumberField

variable {L : Type} [Field L] [NumberField L] (w : HeightOneSpectrum (𝓞 L))

private lemma w217652 {x y : L} (hx : x ≠ 0) (hy : y ≠ 0) :
    w698702 w (x * y) = w698702 w x + w698702 w y := by
  unfold w698702
  rw [map_mul, WithZero.log_mul ((Valuation.ne_zero_iff _).2 hx) ((Valuation.ne_zero_iff _).2 hy)]
  ring

private lemma w558492 {x y : L} (hx : x ≠ 0) (hy : y ≠ 0) :
    w698702 w (x / y) = w698702 w x - w698702 w y := by
  unfold w698702
  rw [map_div₀, WithZero.log_div ((Valuation.ne_zero_iff _).2 hx) ((Valuation.ne_zero_iff _).2 hy)]
  ring

private lemma w690044 (x : L) (n : ℕ) : w698702 w (x ^ n) = n * w698702 w x := by
  unfold w698702
  rw [map_pow, WithZero.log_pow, nsmul_eq_mul]
  ring

private lemma w977453 : w698702 w (0 : L) = 0 := by
  unfold w698702
  rw [map_zero, WithZero.log_zero, neg_zero]

private lemma w932325 {x : L} (hx : w.valuation L x = 1) : w698702 w x = 0 := by
  unfold w698702
  rw [hx, WithZero.log_one, neg_zero]

private lemma w714523 {x : L} (hx : x ≠ 0) : 0 < w698702 w x ↔ w.valuation L x < 1 := by
  unfold w698702
  rw [neg_pos, ← WithZero.log_one, WithZero.log_lt_log ((Valuation.ne_zero_iff _).2 hx) one_ne_zero]

private lemma w569388 (w911673 : w.valuation L 6 = 1) : w.valuation L 1728 = 1 := by
  have h2 : w.valuation L 2 ≤ 1 := by
    have h := w.valuation_le_one (K := L) (2 : 𝓞 L)
    exact_mod_cast h
  have h3 : w.valuation L 3 ≤ 1 := by
    have h := w.valuation_le_one (K := L) (3 : 𝓞 L)
    exact_mod_cast h
  have h23 : w.valuation L 2 * w.valuation L 3 = 1 := by
    rw [← map_mul, show (2 : L) * 3 = 6 by norm_num, w911673]
  have h2' : w.valuation L 2 = 1 := by
    refine le_antisymm h2 ?_
    calc 1 = w.valuation L 2 * w.valuation L 3 := h23.symm
      _ ≤ w.valuation L 2 * 1 := by gcongr
      _ = w.valuation L 2 := mul_one _
  have w977972 : w.valuation L 3 = 1 := by rwa [h2', one_mul] at h23
  rw [show (1728 : L) = 2 ^ 6 * 3 ^ 3 by norm_num, map_mul, map_pow, map_pow, h2', w977972, one_pow, one_pow,
    one_mul]

private lemma w800917 {c₄ c₆ Δ : L} (hdisc : 1728 * Δ = c₄ ^ 3 - c₆ ^ 2) (hΔ : Δ ≠ 0)
    (hunit : w.valuation L 1728 = 1) (hpos : 0 < w698702 w (c₄ ^ 3 / Δ)) :
    3 * w698702 w c₄ - w698702 w Δ = w698702 w (c₄ ^ 3 / Δ) ∧ 2 * w698702 w c₆ - w698702 w Δ = 0 := by
  have hsub : c₄ ^ 3 / Δ - 1728 = c₆ ^ 2 / Δ := by
    field_simp
    linear_combination -hdisc
  have hc₄ : c₄ ≠ 0 := by
    rintro rfl
    rw [zero_pow three_ne_zero, zero_div, w977453] at hpos
    exact lt_irrefl _ hpos
  have hj : c₄ ^ 3 / Δ ≠ 0 := div_ne_zero (pow_ne_zero _ hc₄) hΔ
  have hlt : w.valuation L (c₄ ^ 3 / Δ) < w.valuation L 1728 := hunit ▸ (w714523 w hj).1 hpos
  have w107972 : w.valuation L (c₄ ^ 3 / Δ - 1728) = 1 := by
    rw [Valuation.map_sub_eq_of_lt_right _ hlt, hunit]
  have w857313 : c₆ ≠ 0 := by
    rintro rfl
    rw [hsub, zero_pow two_ne_zero, zero_div, map_zero] at w107972
    exact zero_ne_one w107972
  have hb := w932325 w w107972
  rw [hsub, w558492 w (pow_ne_zero _ w857313) hΔ, w690044] at hb
  rw [w558492 w (pow_ne_zero _ hc₄) hΔ, w690044]
  push_cast at hb ⊢
  constructor <;> linarith

theorem w173438 : w683255 := by
  intro L _ _ w c₄ c₆ Δ y k hdisc hΔ hy w911673 hj hk hN
  have hunit := w569388 w w911673
  have hN' : w698702 w (y ^ 24 / Δ ^ (2 * k)) = 24 * w698702 w y - (2 * k : ℕ) * w698702 w Δ := by
    rw [w558492 w (pow_ne_zero _ hy) (pow_ne_zero _ hΔ), w690044, w690044]
    push_cast
    ring
  rw [hN'] at hN ⊢
  have hsub : c₄ ^ 3 / Δ - 1728 = c₆ ^ 2 / Δ := by
    field_simp
    linear_combination -hdisc
  unfold w985259
  split_ifs with hB hA₁ hA₂
  · have w857313 : c₆ ≠ 0 := by
      rintro rfl
      rw [hsub, zero_pow two_ne_zero, zero_div, w977453] at hB
      exact zero_ne_one hB
    have hc₄ : c₄ ≠ 0 := by
      rintro rfl
      rw [zero_pow three_ne_zero, zero_div, zero_sub] at hB
      unfold w698702 at hB
      rw [Valuation.map_neg, hunit, WithZero.log_one, neg_zero] at hB
      exact zero_ne_one hB
    have w261566 : w698702 w (c₄ ^ 3 / Δ) = 0 := by
      by_contra w713276
      have h₁ := (w714523 w (div_ne_zero (pow_ne_zero _ hc₄) hΔ)).1
        (lt_of_le_of_ne hj (Ne.symm w713276))
      have hs : c₄ ^ 3 / Δ - 1728 ≠ 0 := by
        rw [hsub]
        exact div_ne_zero (pow_ne_zero _ w857313) hΔ
      have h₂ := (w714523 w hs).1 (by rw [hB]; exact one_pos)
      have hle := Valuation.map_sub (w.valuation L) (c₄ ^ 3 / Δ) (c₄ ^ 3 / Δ - 1728)
      rw [sub_sub_cancel, hunit] at hle
      exact absurd hle (not_le.2 (max_lt h₁ h₂))
    rw [hsub, w558492 w (pow_ne_zero _ w857313) hΔ, w690044] at hB
    rw [w558492 w (pow_ne_zero _ hc₄) hΔ, w690044] at w261566
    push_cast at hB w261566
    rcases hk with rfl | ⟨rfl, -⟩ <;> · push_cast at hN ⊢; omega
  · obtain ⟨rfl, hA⟩ := hA₁
    obtain ⟨ha, hb⟩ := w800917 w hdisc hΔ hunit (by rw [hA]; exact one_pos)
    rw [hA] at ha
    push_cast at hN ⊢
    omega
  · obtain ⟨rfl, hA⟩ := hA₂
    obtain ⟨ha, hb⟩ := w800917 w hdisc hΔ hunit (by rw [hA]; exact two_pos)
    rw [hA] at ha
    push_cast at hN ⊢
    omega
  · exact_mod_cast hN

end w439130.v262029.v131027
