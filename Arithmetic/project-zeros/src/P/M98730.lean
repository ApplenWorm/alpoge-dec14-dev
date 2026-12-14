module

public import P.M26907
public import P.M95856

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace w920300.w117123

open w883580 w883580.Field w357961 w357961.w080701 w903466

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem w852761 :
    ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ w402844 : ℕ, c₀ ≤ w402844 → ∀ (w908345 w066321 c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (w231743 : w177254 L β₀ A a c B) (R : w497097 w231743 K₀ Q cH w908345 w402844 w066321), x₀ ≤ w231743.x →
      (Fintype.card R.w558414 : ℝ) ≤ R.Z ∧ R.w141361 ≤ R.Z := by
  intro β₀ A a K₀ Q cH
  refine ⟨0, fun w402844 _ w908345 w066321 c B => ⟨8, fun w231743 R hx => ?_⟩⟩
  have hx1 : (1 : ℝ) ≤ w231743.x := by linarith
  have hx0 : (0 : ℝ) < w231743.x := by linarith
  have ha := R.w128842
  have w966046 : 0 ≤ w231743.x ^ a := Real.rpow_nonneg hx0.le _
  have w555566 : w231743.x ^ a ≤ w231743.x ^ (a + 3) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  have w462571 : 8 * w231743.x ^ (a + 3) ≤ w231743.x ^ (4 * (a + 30)) := by
    have h1 : w231743.x ^ (4 * (a + 30)) = w231743.x ^ (a + 3) * w231743.x ^ (3 * a + 117) := by
      rw [← Real.rpow_add hx0]; congr 1; ring
    have h2 : w231743.x ^ (1 : ℝ) ≤ w231743.x ^ (3 * a + 117) :=
      Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
    rw [Real.rpow_one] at h2
    rw [h1]
    have : 0 ≤ w231743.x ^ (a + 3) := Real.rpow_nonneg hx0.le _
    nlinarith
  have w190203 : (1 : ℝ) ≤ R.q₀ := by exact_mod_cast R.w639599.one_lt.le
  have w720522 : (8 : ℝ) ≤ R.q₀ := by
    have hE : (1 : ℝ) ≤ (a + 12) * cH + 10 * (a + 8) := by
      have : (0 : ℝ) ≤ (a + 12) * cH := mul_nonneg (by linarith) (Nat.cast_nonneg _)
      linarith
    calc (8 : ℝ) ≤ w231743.x := hx
      _ = w231743.x ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ w231743.x ^ ((a + 12) * cH + 10 * (a + 8)) := Real.rpow_le_rpow_of_exponent_le hx1 hE
      _ ≤ R.q₀ := R.w313123
  have w179243 : (2 : ℝ) ≤ Real.log R.q₀ := by
    have w376869 : Real.log 8 = 3 * Real.log 2 := by
      rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; norm_num
    have := Real.log_two_gt_d9
    have := Real.log_le_log (by norm_num) w720522
    linarith
  have w760081 : 0 < R.w253013 := by
    unfold w497097.w253013
    exact div_pos (lt_of_lt_of_le (Real.rpow_pos_of_pos hx0 _) w231743.w835297) (by exact_mod_cast R.w309291)
  have w272514 : R.w253013 ≤ 1 / 10 := by
    unfold w497097.w253013
    have : w231743.η / R.M₀ ≤ w231743.η :=
      div_le_self (le_trans (Real.rpow_pos_of_pos hx0 _).le w231743.w835297) (by exact_mod_cast R.w309291)
    linarith [w231743.w551512]
  have hpc : (R.v958648 : ℝ) ≤ 3 * R.w388437 := w672787 w760081 w272514 (by simpa [w497097.w388437] using w179243)
  have w800729 : R.w388437 = Real.log R.q₀ := rfl
  have hlq : Real.log R.q₀ ≤ R.q₀ := by
    linarith [Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < R.q₀)]
  have hcard : (Fintype.card R.w558414 : ℝ) = w231743.N + w231743.I * R.v958648 := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]; push_cast; ring
  have hP : (Fintype.card R.w558414 : ℝ) ≤ 4 * w231743.x ^ a * R.q₀ := by
    rw [hcard]
    have w194003 : (R.v958648 : ℝ) ≤ 3 * R.q₀ := by linarith
    have w310256 : (0 : ℝ) ≤ R.v958648 := Nat.cast_nonneg _
    have h1 : (w231743.N : ℝ) + w231743.I * R.v958648 ≤ w231743.x ^ a + w231743.x ^ a * (3 * R.q₀) :=
      add_le_add w231743.w880545 (mul_le_mul w231743.w420302 w194003 w310256 w966046)
    nlinarith [mul_le_mul_of_nonneg_left w190203 w966046]
  have w512847 : w231743.x ^ (4 * (a + 30)) * R.q₀ ≤ R.Z := by
    have hg : 0 < Fintype.card (L ≃ₐ[ℚ] L) := Fintype.card_pos
    have hq : (R.q₀ : ℝ) ≤ (R.q₀ : ℝ) ^ (10 * Fintype.card (L ≃ₐ[ℚ] L)) := le_self_pow₀ w190203 (by omega)
    have := R.w357577
    have hxp : 0 ≤ w231743.x ^ (4 * (a + 30)) := Real.rpow_nonneg hx0.le _
    nlinarith [mul_le_mul_of_nonneg_left hq hxp]
  have w869241 : (0 : ℝ) ≤ R.q₀ := by linarith
  have w054286 : 0 ≤ w231743.x ^ (a + 3) := Real.rpow_nonneg hx0.le _
  have hmid : 4 * w231743.x ^ a * R.q₀ ≤ w231743.x ^ (4 * (a + 30)) * R.q₀ := by
    nlinarith [mul_le_mul_of_nonneg_right w555566 w869241, mul_le_mul_of_nonneg_right w462571 w869241,
      mul_nonneg w054286 w869241]
  have hd : (Fintype.card w231743.w.D : ℝ) ≤ w231743.x := by
    have hdc : (Fintype.card w231743.w.D : ℝ) ≤ w231743.w.w809109 := w231743.w.w949725.w242273
    have w005232 := w231743.w370779.w490487
    have w246520 : Real.log w231743.x ≤ w231743.x := by linarith [Real.log_le_sub_one_of_pos hx0]
    rcases le_or_gt 1 w231743.w.w809109 with h1 | h1
    · have : w231743.w.w809109 ≤ w231743.w.w809109 ^ 10 := le_self_pow₀ h1 (by norm_num)
      linarith
    · linarith
  refine ⟨by linarith, ?_⟩
  have hx3 : w231743.x ^ (a + 3) = w231743.x ^ a * w231743.x ^ 3 := by
    rw [Real.rpow_add hx0]; congr 1; exact_mod_cast Real.rpow_natCast w231743.x 3
  have hP0 : (0 : ℝ) ≤ Fintype.card R.w558414 := Nat.cast_nonneg _
  have w579870 : (0 : ℝ) ≤ Fintype.card w231743.w.D := Nat.cast_nonneg _
  have w881253 : 0 ≤ Real.log w231743.q := le_trans (sq_nonneg _) w231743.w455381
  have h4 : 0 ≤ 4 * w231743.x ^ a * R.q₀ := by positivity
  have hH : R.w141361 ≤ 4 * w231743.x ^ a * R.q₀ * w231743.x * (2 * w231743.x ^ 2) := by
    unfold w497097.w141361
    exact mul_le_mul (mul_le_mul hP hd w579870 h4) w231743.w141350 w881253 (mul_nonneg h4 hx0.le)
  have w376869 : 4 * w231743.x ^ a * R.q₀ * w231743.x * (2 * w231743.x ^ 2) = 8 * w231743.x ^ (a + 3) * R.q₀ := by
    rw [hx3]; ring
  nlinarith [mul_le_mul_of_nonneg_right w462571 w869241]

end w920300.w117123
