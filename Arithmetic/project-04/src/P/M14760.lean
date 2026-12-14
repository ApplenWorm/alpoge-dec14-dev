module

public import P.M45620

@[expose] public section

namespace w387988.w593100

open w351061 IsDedekindDomain NumberField WeierstrassCurve

private theorem w848680 (v : HeightOneSpectrum (𝓞 ℚ)) (n : ℤ) :
    v.valuation ℚ (n : ℚ) ≤ 1 := by
  simpa using v.valuation_le_one (K := ℚ) (n : 𝓞 ℚ)

private theorem w173529 (v : HeightOneSpectrum (𝓞 ℚ)) (W : WeierstrassCurve ℤ) :
    w737083 v (W.baseChange ℚ) := by
  simp only [w737083, w601363, Nat.cast_zero, neg_zero, WithZero.exp_zero]
  exact ⟨w848680 v _, w848680 v _,
    w848680 v _, w848680 v _, w848680 v _⟩

private theorem w426258 (v : HeightOneSpectrum (𝓞 ℚ)) {a b : ℤ}
    (h : IsCoprime a b) : v.valuation ℚ (a : ℚ) = 1 ∨ v.valuation ℚ (b : ℚ) = 1 := by
  obtain ⟨x, y, hxy⟩ := h
  have hq : (x : ℚ) * a + y * b = 1 := by exact_mod_cast hxy
  by_contra w713276
  rw [not_or] at w713276
  have ha := lt_of_le_of_ne (w848680 v a) w713276.1
  have hb := lt_of_le_of_ne (w848680 v b) w713276.2
  have hlt : v.valuation ℚ ((x : ℚ) * a + y * b) < 1 := by
    refine Valuation.map_add_lt _ ?_ ?_ <;> rw [map_mul]
    · exact (mul_le_of_le_one_left' (w848680 v x)).trans_lt ha
    · exact (mul_le_of_le_one_left' (w848680 v y)).trans_lt hb
  rw [hq, map_one] at hlt
  exact lt_irrefl _ hlt

theorem w996604 : w233805 := by
  intro hunit W hΔ hcop
  have w870431 : (W.baseChange ℚ).Δ ≠ 0 := by simpa [baseChange, map_Δ] using hΔ
  have w354342 (v : HeightOneSpectrum (𝓞 ℚ)) : v405730 v (W.baseChange ℚ) ≠ 2 := by
    have := hunit ℚ v _ w870431 (w173529 v W) (by
      simpa [baseChange, map_Δ, map_c₄] using w426258 v hcop)
    omega
  simp [w824604, w354342]

end w387988.w593100
