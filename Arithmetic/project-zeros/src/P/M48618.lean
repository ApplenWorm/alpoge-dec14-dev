module

public import P.M97598
public import P.M42641

@[expose] public section

open scoped NumberField

noncomputable section

namespace w920300.v493898.w279984

open w920300 w920300.v493898 w883580.Field.v690086

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w580392 (w₀ : w178017 L) (ϖ : 𝓞 L) {β₀ c₁ : ℝ} (hβ₀ : 0 < β₀) (w183792 : β₀ ≤ 1 / 100) (hc₁ : 0 < c₁)
    (C : ℝ) {δ : ℝ} (hδ : 0 < δ) {A aQ c₀ : ℝ} (hA : 0 ≤ A) (hc₀ : 2 * A + |aQ| + 20 ≤ c₀) :
    ∃ x₂ : ℝ, ∀ x : ℝ, x₂ ≤ x → ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ x ^ (0.9 : ℝ) →
    ∀ N M : ℕ, 1 ≤ N → 1 ≤ M → ((N * n * M : ℕ) : ℝ) ≤ x ^ aQ →
    ∀ W : ℝ, ((N * n * M : ℕ) : ℝ) * (c₁ ^ 2 * n / (4 * β₀)) ≤ W → W ≤ ((N * n * M : ℕ) : ℝ) * n →
    ∀ h : ℝ, 1 ≤ h → (x ^ c₀) ^ 50 ≤ h → ∀ w003666 : ℝ, x ^ 2 ≤ w003666 →
    w003666 ≤ 2 * x ^ 2 + v888293 w₀ ϖ * n + Real.log x ^ 3 → ∀ ν : ℝ, 0 ≤ ν →
    ν ^ 2 ≤ 2000 * Fintype.card (L ≃ₐ[ℚ] L) * (n : ℝ) ^ 4 → ∀ eL : ℝ, 0 ≤ eL → eL ≤ 1 →
      0 ≤ h * W * w003666 + ((N * n * M : ℕ) : ℝ) * h * n ^ 2 *
          (C * Real.log n + δ / (1000 * Fintype.card (L ≃ₐ[ℚ] L)) * Real.log x) ∧
      h * W * w003666 + ((N * n * M : ℕ) : ℝ) * h * n ^ 2 *
          (C * Real.log n + δ / (1000 * Fintype.card (L ≃ₐ[ℚ] L)) * Real.log x) ≤ h ^ 2 * x ^ (100 * c₀) ∧
      w761646 (Fintype.card (L ≃ₐ[ℚ] L)) n (w226739 N n M)
          (h * W * w003666 + ((N * n * M : ℕ) : ℝ) * h * n ^ 2 *
            (C * Real.log n + δ / (1000 * Fintype.card (L ≃ₐ[ℚ] L)) * Real.log x))
          (x ^ c₀) h ν (w915061 w₀ ϖ) eL + w334975 A x * (x ^ c₀) ^ 46 ≤ h ^ 2 * x ^ (100 * c₀) ∧
      (2 : ℝ) ^ w334975 A x / (64 * n) *
          (w761646 (Fintype.card (L ≃ₐ[ℚ] L)) n (w226739 N n M)
            (h * W * w003666 + ((N * n * M : ℕ) : ℝ) * h * n ^ 2 *
              (C * Real.log n + δ / (1000 * Fintype.card (L ≃ₐ[ℚ] L)) * Real.log x))
            (x ^ c₀) h ν (w915061 w₀ ϖ) eL + w334975 A x * (x ^ c₀) ^ 46) ≤ h ^ 2 * x ^ (100 * c₀) := by
  classical
  set d : ℕ := Fintype.card (L ≃ₐ[ℚ] L) with w760176
  have w110546 : (1 : ℝ) ≤ d := by
    have : 0 < d := Fintype.card_pos
    exact_mod_cast this
  set w189078 := w915061 w₀ ϖ with w190810
  set w690420 := v888293 w₀ ϖ with w902199
  have w305907 : 0 ≤ w690420 := by
    have : 0 ≤ Real.log (max (w494630 w₀ ϖ) 4) :=
      Real.log_nonneg (le_trans (by norm_num) (le_max_right _ _))
    simp only [w902199, v888293]
    linarith
  set w926895 : ℝ := 3 + w690420 + |C| + δ with w400209
  set E2 : ℝ := 3000 * d * w926895 + |w189078| * (4000 * d + 50) + 2 * |w189078| + 3 + (4 * A + 25) with w238992
  set B : ℝ := |C| / (25 * c₁ ^ 2) with hB
  have w087074 : 0 ≤ w926895 := by positivity
  have w704217 : w926895 ≤ E2 := by
    have : w926895 ≤ 3000 * d * w926895 := le_mul_of_one_le_left w087074 (by linarith)
    have := abs_nonneg w189078
    have : 0 ≤ |w189078| * (4000 * d + 50) := by positivity
    linarith
  have hB0 : 0 ≤ B := by positivity
  refine ⟨max (max 32 E2) ((B + 1) ^ 5), ?_⟩
  intro x hx n hn1 hnx N M hN hM hK W w537358 w390048 h w420040 w926722 w003666 w395500 w603552 ν w221587 hν eL w027846 w467043
  have hx32 : 32 ≤ x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx
  have w794496 : E2 ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hxB : (B + 1) ^ 5 ≤ x := le_trans (le_max_right _ _) hx
  have hx1 : (1 : ℝ) ≤ x := by linarith
  have hx0 : (0 : ℝ) < x := by linarith
  have hK1 : (1 : ℝ) ≤ ((N * n * M : ℕ) : ℝ) := by
    have : 0 < N * n * M := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
    exact_mod_cast this
  have w341484 : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have w928120 : (n : ℝ) ≤ x ^ (9 / 10 : ℝ) := by
    have e : (0.9 : ℝ) = 9 / 10 := by norm_num
    rw [← e]
    exact hnx
  have w719159 : (n : ℝ) ≤ x := by
    have := Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num : (9 / 10 : ℝ) ≤ 1)
    rw [Real.rpow_one] at this
    linarith
  have hKP : ((N * n * M : ℕ) : ℝ) ≤ x ^ |aQ| :=
    le_trans hK (Real.rpow_le_rpow_of_exponent_le hx1 (le_abs_self aQ))
  have hP1 : 1 ≤ x ^ |aQ| := Real.one_le_rpow hx1 (abs_nonneg _)
  have w515311 : x ^ |aQ| * x ^ 7 ≤ x ^ c₀ :=
    w101200 hx1 (by linarith [abs_nonneg aQ])
  have hxS : x ≤ x ^ c₀ := by
    have := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith [abs_nonneg aQ] : (1 : ℝ) ≤ c₀)
    rwa [Real.rpow_one] at this
  have hS1 : 1 ≤ x ^ c₀ := by linarith
  have w767044 : 0 ≤ h := by linarith
  rw [w025391 hx0.le]
  set S : ℝ := x ^ c₀ with w677583
  set P : ℝ := x ^ |aQ| with w799076
  set K : ℝ := ((N * n * M : ℕ) : ℝ) with w423438
  have w646482 : S ^ 50 ≤ h := w926722
  set δ' : ℝ := δ / (1000 * d) with w472162
  have w604623 : 0 ≤ δ' := by positivity
  have w884580 : δ' ≤ δ := div_le_self hδ.le (by linarith)
  have key : |C| * (n : ℝ) ^ 2 ≤ 25 * c₁ ^ 2 * x ^ 2 := by
    have h1 := w625788 hx1 hB0 (by linarith) w928120 hxB
    have hc : 0 < 25 * c₁ ^ 2 := by positivity
    have e : |C| = 25 * c₁ ^ 2 * B := by
      simp only [hB]
      field_simp
    rw [e, mul_assoc]
    exact mul_le_mul_of_nonneg_left h1 hc.le
  have w547309 : 0 ≤ W := by
    have : 0 ≤ K * (c₁ ^ 2 * n / (4 * β₀)) := by positivity
    linarith
  have w881253 : 0 ≤ w003666 := le_trans (by positivity) w395500
  have w930594 := w209678 (by linarith) w767044 w341484 hx1 hβ₀ w183792 w537358 w395500 w604623 key
  have w932283 := w698466 (C := C) (by linarith) hKP w767044 w341484 w719159 w547309 w390048 w881253 w603552 w305907 w604623 w884580
  obtain ⟨ha0, w350689, w457028⟩ := w479850 hK1
  have hY := w668757 (w189078 := w189078) (A := A) (eL := eL) w110546 w341484 w719159 hx1 hxS w515311 hP1 ha0 w350689
    (le_trans w457028 hKP) w930594 w932283 w087074 w420040 w221587 hν w027846 w467043 hA w794496
  have hfin : h * S ^ 50 ≤ h ^ 2 * S ^ 100 := by
    have l1 : h * S ^ 50 ≤ h * S ^ 150 := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hS1 (by norm_num)) w767044
    have e : h * S ^ 150 = (h * S ^ 100) * S ^ 50 := by ring
    have w079641 : (h * S ^ 100) * S ^ 50 ≤ (h * S ^ 100) * h := mul_le_mul_of_nonneg_left w646482 (by positivity)
    have e2 : (h * S ^ 100) * h = h ^ 2 * S ^ 100 := by ring
    linarith
  have w906466 : h * S ^ 48 ≤ h * S ^ 50 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hS1 (by norm_num)) w767044
  refine ⟨w930594, ?_, by linarith, ?_⟩
  · have l1 : h * (P * x ^ 4) * w926895 ≤ h * S * S := by
      have w306932 : P * x ^ 4 ≤ S :=
        le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx1 (by norm_num)) (by linarith)) w515311
      exact mul_le_mul (mul_le_mul_of_nonneg_left w306932 w767044) (le_trans w704217 (le_trans w794496 hxS)) w087074
        (by positivity)
    have w079641 : h * S * S ≤ h * S ^ 50 := by
      have e : h * S * S = h * S ^ 2 := by ring
      rw [e]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hS1 (by norm_num)) w767044
    linarith
  · set Y := w761646 d n (w226739 N n M) (h * W * w003666 + K * h * n ^ 2 * (C * Real.log n + δ' * Real.log x))
      S h ν w189078 eL + w334975 A x * S ^ 46 with w850221
    have w085608 : 0 ≤ (2 : ℝ) ^ w334975 A x / (64 * n) := by positivity
    have f1 : (2 : ℝ) ^ w334975 A x / (64 * n) ≤ S ^ 2 :=
      w404603 hA hx1 (Real.rpow_le_rpow_of_exponent_le hx1 (by linarith [abs_nonneg aQ]))
        (by linarith) w341484
    rcases le_total Y 0 with w597482 | w597482
    · have l1 : (2 : ℝ) ^ w334975 A x / (64 * n) * Y ≤ 0 := mul_nonpos_of_nonneg_of_nonpos w085608 w597482
      have w079641 : 0 ≤ h ^ 2 * S ^ 100 := by positivity
      linarith
    · have l1 : (2 : ℝ) ^ w334975 A x / (64 * n) * Y ≤ S ^ 2 * (h * S ^ 48) :=
        mul_le_mul f1 hY w597482 (by positivity)
      have e : S ^ 2 * (h * S ^ 48) = h * S ^ 50 := by ring
      linarith

end w920300.v493898.w279984
