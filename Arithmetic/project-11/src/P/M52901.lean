import P.M21713
section

namespace w403962.w560503
open w439130 w439130.v447140 w439130.v447140.v804606
theorem w699848 {N r : ℕ} (hr : 2 ≤ r) (a : Fin N → ℕ) {l s₃ w553964 : ℝ}
    (hl : 0 ≤ l) (hs : 0 ≤ s₃) (hlg : 0 ≤ w553964) :
    l * (((∑ i, a i : ℕ) : ℝ) - 1) * w553964 - (l * ((N : ℝ) + 1) / r + s₃) * (((∑ i, a i : ℕ) : ℝ) *
        w553964) ≤
      max 0 (l * (((∑ i, w709325 r a i : ℕ) : ℝ) - 1) - s₃) * (w119130 r a : ℝ) * w553964 := by
  obtain ⟨-, w029414, -, w976842⟩ := w022040 N r a hr
  have w967578 : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  have w532320 : (0 : ℝ) ≤ w119130 r a := Nat.cast_nonneg _
  have hR : 0 ≤ max 0 (l * (((∑ i, w709325 r a i : ℕ) : ℝ) - 1) - s₃) * (w119130 r a : ℝ) * w553964 :=
    mul_nonneg (mul_nonneg (le_max_left _ _) w532320) hlg
  rcases Nat.eq_zero_or_pos (∑ i, a i) with h0 | hpos
  · rw [h0, Nat.cast_zero]
    have e0 : l * (0 - 1) * w553964 - (l * ((N : ℝ) + 1) / r + s₃) * (0 * w553964) = -(l * w553964) := by ring
    rw [e0]
    linarith [mul_nonneg hl hlg]
  · have w509234 : (w119130 r a : ℝ) ≤ ((∑ i, a i : ℕ) : ℝ) := by exact_mod_cast w976842 hpos
    set A : ℝ := ((∑ i, a i : ℕ) : ℝ)
    set E : ℝ := ((∑ i, w709325 r a i : ℕ) : ℝ)
    set k : ℝ := (w119130 r a : ℝ)
    have h1 : (l * (E - 1) - s₃) * k * w553964 ≤ max 0 (l * (E - 1) - s₃) * k * w553964 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) w532320) hlg
    have h2 : l * (A - 1 - ((N : ℝ) + 1) * A / r) * w553964 ≤ l * (k * (E - 1)) * w553964 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left w029414 hl) hlg
    have h3 : s₃ * k * w553964 ≤ s₃ * A * w553964 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left w509234 hs) hlg
    have e1 : (l * (E - 1) - s₃) * k * w553964 = l * (k * (E - 1)) * w553964 - s₃ * k * w553964 := by ring
    have e2 : l * (A - 1) * w553964 - (l * ((N : ℝ) + 1) / r + s₃) * (A * w553964) =
        l * (A - 1 - ((N : ℝ) + 1) * A / r) * w553964 - s₃ * A * w553964 := by ring
    rw [e2]
    linarith

theorem w416247 : w788963 := by
  intro N d r l s₃ Δ J ι _ a w553964 hr hl hs hΔ w513829 hlg w775723 hS
  have w967578 : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  have hc : 0 ≤ l * ((N : ℝ) + 1) / r + s₃ := by positivity
  have hsum := Finset.sum_le_sum fun P (_ : P ∈ Finset.univ) =>
    w699848 hr (a P) hl hs (hlg P)
  have e : ∑ P, (l * (((∑ i, a P i : ℕ) : ℝ) - 1) * w553964 P -
        (l * ((N : ℝ) + 1) / r + s₃) * (((∑ i, a P i : ℕ) : ℝ) * w553964 P)) =
      l * ∑ P, (((∑ i, a P i : ℕ) : ℝ) - 1) * w553964 P -
        (l * ((N : ℝ) + 1) / r + s₃) * ∑ P, ((∑ i, a P i : ℕ) : ℝ) * w553964 P := by
    rw [Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum]
    congr 1 <;> exact Finset.sum_congr rfl fun P _ => by ring
  rw [e] at hsum
  have w234599 := mul_le_mul_of_nonneg_left hS hc
  have w036682 : ((N : ℝ) + 1) * (6 * N) / r ≤ Δ / 4 := by
    rw [div_le_iff₀ w967578]
    nlinarith
  have w552819 : 0 ≤ l * d * J := by positivity
  have h4 : ((N : ℝ) + 1) * (6 * N) / r * (l * d * J) ≤ Δ / 4 * (l * d * J) :=
    mul_le_mul_of_nonneg_right w036682 w552819
  have w694113 : (l * ((N : ℝ) + 1) / r + s₃) * (6 * (d : ℝ) * N * J) =
      ((N : ℝ) + 1) * (6 * N) / r * (l * d * J) + 6 * (d : ℝ) * N * s₃ * J := by ring
  have w033666 : Δ / 4 * (l * d * J) = l * d * Δ * J / 4 := by ring
  linarith

end w403962.w560503
