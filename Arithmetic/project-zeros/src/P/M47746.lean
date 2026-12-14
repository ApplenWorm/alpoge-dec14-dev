module

public import P.M26907

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace w920300.w413812

open w883580 w883580.Field w357961 w357961.w080701 w903466

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {β₀ A a : ℝ} {c : ℕ} {B : ℝ} {w231743 : w177254 L β₀ A a c B} {K₀ Q cH w908345 w402844 w066321 : ℕ}

theorem w817643 (β₀ A a : ℝ) (K₀ Q cH w908345 w402844 w066321 c : ℕ) (B C : ℝ) : ∃ x₀ : ℝ,
    ∀ (w231743 : w177254 L β₀ A a c B) (R : w497097 w231743 K₀ Q cH w908345 w402844 w066321), x₀ ≤ w231743.x →
      2 * |C| * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) ^ 2 * (w231743.sc.n : ℝ) ^ 2 * (((w231743.K + 2 : ℕ) : ℝ) + 1) *
          Real.log R.q₀ * Real.exp (-(Real.log R.q₀ - Real.log w231743.x) / 10) ≤
        1 / (3 * Real.sqrt w231743.x) := by
  have key : ∀ (F E x P e n K l : ℝ), 0 ≤ F → 0 ≤ E → 1 ≤ x → 48 * F * (1 + E) ≤ x → 1 ≤ P → 0 ≤ e →
      P * e * x ^ 9 ≤ 1 → 0 ≤ n → n ≤ 2 * x → 0 ≤ K → K ≤ 4 * x * P → 0 ≤ l → l ≤ (1 + E) * x →
      F * n ^ 2 * K * l * e ≤ 1 / (3 * Real.sqrt x) := by
    intro F E x P e n K l hF hE hx hxF hP he0 he w143865 hn hK0 hK w308160 hl
    have hx0 : 0 ≤ x := by linarith
    have hPe : 0 ≤ P * e := mul_nonneg (by linarith) he0
    have hn2 : n ^ 2 ≤ (2 * x) ^ 2 := pow_le_pow_left₀ w143865 hn 2
    have h1 : F * n ^ 2 * K * l * e ≤ F * (2 * x) ^ 2 * (4 * x * P) * ((1 + E) * x) * e := by
      apply mul_le_mul_of_nonneg_right _ he0
      apply mul_le_mul _ hl w308160 (by positivity)
      apply mul_le_mul (mul_le_mul_of_nonneg_left hn2 hF) hK hK0 (by positivity)
    have hsq : Real.sqrt x ≤ x := by
      calc Real.sqrt x ≤ Real.sqrt (x ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
        _ = x := Real.sqrt_sq hx0
    have hs0 : 0 ≤ Real.sqrt x := Real.sqrt_nonneg x
    have w533691 : 0 < 3 * Real.sqrt x := by
      have : 0 < Real.sqrt x := Real.sqrt_pos.mpr (by linarith)
      linarith
    refine le_trans h1 ?_
    rw [le_div_iff₀ w533691]
    calc F * (2 * x) ^ 2 * (4 * x * P) * ((1 + E) * x) * e * (3 * Real.sqrt x)
        = (48 * F * (1 + E)) * Real.sqrt x * x ^ 4 * (P * e) := by ring
      _ ≤ x * x * x ^ 4 * (P * e) := by
        apply mul_le_mul_of_nonneg_right _ hPe
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact mul_le_mul hxF hsq hs0 hx0
      _ = x ^ 6 * (P * e) := by ring
      _ ≤ x ^ 9 * (P * e) := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hx (by norm_num)) hPe
      _ = P * e * x ^ 9 := by ring
      _ ≤ 1 := he
  refine ⟨max 2 (48 * (2 * |C| * (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) ^ 2) *
    (1 + ((a + 12) * (cH : ℝ) + 10 * (a + 8)))), ?_⟩
  intro w231743 R hx
  have hx2 : 2 ≤ w231743.x := le_trans (le_max_left _ _) hx
  have w755455 := le_trans (le_max_right _ _) hx
  have hx0 : 0 < w231743.x := by linarith
  have hx1 : 1 ≤ w231743.x := by linarith
  have ha := R.w128842
  have w702812 : (1 : ℝ) ≤ cH := by exact_mod_cast R.w146648
  have w846707 : 0 ≤ Real.log w231743.x := Real.log_nonneg hx1
  have htx : Real.log w231743.x ≤ w231743.x := by linarith [Real.log_le_sub_one_of_pos hx0]
  have hE : 0 ≤ (a + 12) * (cH : ℝ) + 10 * (a + 8) :=
    add_nonneg (mul_nonneg (by linarith) (Nat.cast_nonneg _)) (by linarith)
  have w094430 : 0 < w231743.x ^ a := Real.rpow_pos_of_pos hx0 a
  have hP1 : 1 ≤ w231743.x ^ a := Real.one_le_rpow hx1 ha
  have hη := w231743.w835297
  rw [Real.rpow_neg hx0.le] at hη
  have w491383 : (w231743.K : ℝ) * (w231743.x ^ a)⁻¹ ≤ Real.log w231743.x := by
    rw [← w231743.w749008]; exact mul_le_mul_of_nonneg_left hη (Nat.cast_nonneg _)
  have w216465 : (w231743.K : ℝ) ≤ Real.log w231743.x * w231743.x ^ a := by
    rwa [← div_eq_mul_inv, div_le_iff₀ w094430] at w491383
  have hK : (((w231743.K + 2 : ℕ) : ℝ) + 1) ≤ 4 * w231743.x * w231743.x ^ a := by
    push_cast
    have h1 : Real.log w231743.x * w231743.x ^ a ≤ w231743.x * w231743.x ^ a := mul_le_mul_of_nonneg_right htx w094430.le
    have h2 : w231743.x ^ a ≤ w231743.x * w231743.x ^ a := le_mul_of_one_le_left w094430.le hx1
    linarith
  have hn : (w231743.sc.n : ℝ) ≤ 2 * w231743.x := by
    rw [w231743.w370779.n_eq]
    have := Nat.ceil_lt_add_one hx0.le
    linarith
  have w975906 : (0 : ℝ) < R.q₀ := by exact_mod_cast R.w639599.pos
  have w308160 : 0 ≤ Real.log R.q₀ := Real.log_nonneg (by exact_mod_cast R.w639599.one_lt.le)
  have w800715 : ((a + 12) * (cH : ℝ) + 10 * (a + 8)) * Real.log w231743.x ≤ Real.log R.q₀ := by
    rw [← Real.log_rpow hx0]
    exact Real.log_le_log (Real.rpow_pos_of_pos hx0 _) R.w313123
  have w974735 : Real.log R.q₀ ≤ Real.log 2 + ((a + 12) * (cH : ℝ) + 10 * (a + 8)) * Real.log w231743.x := by
    rw [← Real.log_rpow hx0, ← Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hx0 _).ne']
    exact Real.log_le_log w975906 R.w993878
  have w203211 : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
  have hl : Real.log R.q₀ ≤ (1 + ((a + 12) * (cH : ℝ) + 10 * (a + 8))) * w231743.x := by
    nlinarith [mul_le_mul_of_nonneg_left htx hE]
  have he : w231743.x ^ a * Real.exp (-(Real.log R.q₀ - Real.log w231743.x) / 10) * w231743.x ^ 9 ≤ 1 := by
    have w004267 : w231743.x ^ 9 = Real.exp (9 * Real.log w231743.x) := by
      rw [show (9 : ℝ) * Real.log w231743.x = ((9 : ℕ) : ℝ) * Real.log w231743.x by norm_num, Real.exp_nat_mul,
        Real.exp_log hx0]
    rw [w004267, Real.rpow_def_of_pos hx0, ← Real.exp_add, ← Real.exp_add, Real.exp_le_one_iff]
    nlinarith [mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ a + 12) (by linarith : (0 : ℝ) ≤ (cH : ℝ) - 1)) w846707,
      mul_nonneg ha w846707]
  exact key _ _ _ _ _ _ _ _ (by positivity) hE hx1 w755455 hP1 (Real.exp_pos _).le he (Nat.cast_nonneg _) hn
    (by positivity) hK w308160 hl

end w920300.w413812
