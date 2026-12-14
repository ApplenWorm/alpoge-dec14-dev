module
public import P.M28826

@[expose] public section

namespace w387988

theorem w176139 {L₁ L₂ : PeriodPair} {ω : ℂ} {β₀ : ℂ}
    (hβ₀ : β₀ ∈ w036980 L₁ L₂)
    (w552367 : β₀ ≠ 0) {N : ℕ} (hN : 0 < N)
    (w502249 : ∀ β ∈ w036980 L₁ L₂, ∃ a b : ℤ, (N : ℂ) * β = (a + b * ω) * β₀)
    (τ : ℂ ≃+* ℂ) (w943983 : τ ω = ω)
    (w157987 : ∀ β ∈ w036980 L₁ L₂, τ β ∈ w036980 L₁ L₂)
    (w267001 : ∀ β ∈ w036980 L₁ L₂, τ.symm β ∈ w036980 L₁ L₂) :
    ∃ u : ℂ, u ^ 12 = 1 ∧ ∀ β ∈ w036980 L₁ L₂, τ β = u * β := by
  obtain ⟨u, hu⟩ : ∃ u : ℂ, u = τ β₀ / β₀ := ⟨_, rfl⟩
  have w830249 : τ β₀ ≠ 0 := fun h => w552367 (τ.injective (h.trans (map_zero τ).symm))
  have hu0 : u ≠ 0 := hu ▸ div_ne_zero w830249 w552367
  have w288543 : τ β₀ = u * β₀ := by rw [hu, div_mul_cancel₀ _ w552367]
  have w607208 : ∀ β ∈ w036980 L₁ L₂, τ β = u * β := by
    intro β hβ
    obtain ⟨a, b, hab⟩ := w502249 β hβ
    have h1 := congrArg τ hab
    simp only [map_mul, map_add, map_natCast, map_intCast, w943983, w288543] at h1
    have w595136 : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
    apply mul_left_cancel₀ w595136
    linear_combination h1 - u * hab
  have w322595 : ∀ β ∈ w036980 L₁ L₂, u * β ∈ w036980 L₁ L₂ := fun β hβ =>
    w607208 β hβ ▸ w157987 β hβ
  have w490991 : ∀ β ∈ w036980 L₁ L₂, u⁻¹ * β ∈ w036980 L₁ L₂ := by
    intro β hβ
    have hγ := w267001 β hβ
    have h1 : β = u * τ.symm β := by rw [← w607208 _ hγ, RingEquiv.apply_symm_apply]
    have h2 : u⁻¹ * β = τ.symm β := by
      rw [eq_comm, eq_inv_mul_iff_mul_eq₀ hu0]
      exact h1.symm
    rw [h2]
    exact hγ
  have hnorm : ‖u‖ = 1 := by
    rcases lt_trichotomy ‖u‖ 1 with h | h | h
    · exact absurd (w269517 w322595 h hβ₀ w552367) hu0
    · exact h
    · have h' : ‖u⁻¹‖ < 1 := by
        rw [norm_inv]
        exact inv_lt_one_of_one_lt₀ h
      exact absurd (w269517 w490991 h' hβ₀ w552367) (inv_ne_zero hu0)
  have hconj : u⁻¹ = (starRingEnd ℂ) u := by
    rw [Complex.inv_def, Complex.normSq_eq_norm_sq, hnorm]
    simp
  have hs : u + u⁻¹ = ((2 * u.re : ℝ) : ℂ) := by rw [hconj, Complex.add_conj]
  have w944985 : ∀ β ∈ w036980 L₁ L₂, (u + u⁻¹) * β ∈ w036980 L₁ L₂ := fun β hβ => by
    rw [add_mul]
    exact add_mem (w322595 β hβ) (w490991 β hβ)
  obtain ⟨m, w795422⟩ : ∃ m : ℤ, 2 * u.re = m := by
    refine ⟨round (2 * u.re), ?_⟩
    have hc : ∀ β ∈ w036980 L₁ L₂,
        ((2 * u.re - round (2 * u.re) : ℝ) : ℂ) * β ∈ w036980 L₁ L₂ := by
      intro β hβ
      have h1 : ((2 * u.re - round (2 * u.re) : ℝ) : ℂ) * β
          = (u + u⁻¹) * β - round (2 * u.re) • β := by
        rw [hs, zsmul_eq_mul]
        push_cast
        ring
      rw [h1]
      exact sub_mem (w944985 β hβ) (zsmul_mem hβ _)
    have hc1 : ‖((2 * u.re - round (2 * u.re) : ℝ) : ℂ)‖ < 1 := by
      rw [Complex.norm_real, Real.norm_eq_abs]
      have := abs_sub_round (2 * u.re)
      linarith
    have h0 := Complex.ofReal_eq_zero.1 (w269517 hc hc1 hβ₀ w552367)
    linarith
  have w304552 : |(m : ℝ)| ≤ 2 := by
    rw [← w795422, abs_mul, abs_two]
    have := Complex.abs_re_le_norm u
    rw [hnorm] at this
    linarith
  have hlo : -2 ≤ m := by
    have := (abs_le.1 w304552).1
    exact_mod_cast this
  have hhi : m ≤ 2 := by
    have := (abs_le.1 w304552).2
    exact_mod_cast this
  have w540136 : u ^ 2 - (m : ℂ) * u + 1 = 0 := by
    have hs' : u + u⁻¹ = (m : ℂ) := by
      rw [hs, w795422]
      push_cast
      rfl
    have h1 : u * u⁻¹ = 1 := mul_inv_cancel₀ hu0
    linear_combination u * hs' - h1
  refine ⟨u, ?_, w607208⟩
  interval_cases m
  · push_cast at w540136
    have h1 : u + 1 = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by linear_combination w540136)
    rw [eq_neg_of_add_eq_zero_left h1]
    norm_num
  · push_cast at w540136
    linear_combination (u - 1) * (u ^ 3 + 1) * (u ^ 6 + 1) * w540136
  · push_cast at w540136
    linear_combination (u ^ 10 - u ^ 8 + u ^ 6 - u ^ 4 + u ^ 2 - 1) * w540136
  · push_cast at w540136
    linear_combination (u + 1) * (u ^ 3 - 1) * (u ^ 6 + 1) * w540136
  · push_cast at w540136
    have h1 : u - 1 = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by linear_combination w540136)
    rw [sub_eq_zero.1 h1]
    norm_num

end w387988
