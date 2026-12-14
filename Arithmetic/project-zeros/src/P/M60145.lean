module
public import P.M02168
public import P.M34272
public import P.M03106

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace w920300.v193216.w058697.w964673

open w883580 w357961 w357961.w080701 w903466 w920300.w047857 w920300.Filter

theorem w061983 {w : w883580.w178017} {sc : w816080} {κ m w990750 C : ℕ} [NeZero w990750] {ϖ : ℝ≥0} {R : ℕ} {Θ : ℝ}
    (hΘ : 100 ≤ Θ) (hκ : (κ : ℝ) ≤ Θ) (hm : (m : ℝ) ≤ Θ) (hC : 8 ≤ C) (hϖ : 0 < (ϖ : ℝ))
    (hR : (ϖ : ℝ) * Θ ^ C ≤ R) (w327706 : Real.log w990750 ≤ Θ) (w154330 : Real.log sc.T ≤ Θ) :
    (∀ v, v477383.w790130 (w889322.smul (w364621 v) (v477383.w062687 (w945523 m 0 v) id
        (v211162 (w := w) 0 v (w877402 ({0} : Finset (w536022 κ 0 → ℤ)) w990750)))) ((R : ℝ) / ϖ) (sc.T)⁻¹) ∧
    (∀ v, v477383.w790130 (w889322.smul (w364621 v) (v211162 (w := w) 0 v (w877402 ({0} : Finset (w536022 κ 0 → ℤ)) w990750)))
        ((R : ℝ) / ϖ) (sc.T)⁻¹) ∧
    ∃ R₀ : ℕ, v477383.w790130 (w889322.w780036 (w := w) (Γ := w799124 ({0} : Finset (w536022 κ 0 → ℤ)) w990750) 1) ((R₀ : ℝ) / ϖ) (sc.T)⁻¹ := by
  have w318966 : (100 : ℝ) ≤ sc.T := sc.w487912
  have w404670 : (0 : ℝ) < sc.T := by linarith
  have w172530 : sc.T ≠ 0 := w404670.ne'
  have he0 : 0 < (sc.T)⁻¹ := inv_pos.mpr w404670
  have w423507 : (0 : ℝ) ≤ Θ := by linarith
  have w511562 : (0 : ℝ) < Θ := by linarith
  have hσ : (1 : ℝ) ≤ Θ := by linarith
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hH : ∀ X : w131897 → w799124 ({0} : Finset (w536022 κ 0 → ℤ)) w990750, w369767 X → w357961.w080701.H X ≤ Θ ^ 2 := by
    intro X hX
    have hcard : Fintype.card (w799124 ({0} : Finset (w536022 κ 0 → ℤ)) w990750) = w990750 ^ κ := by
      simp [w799124, w536022, Fintype.card_prod, Fintype.card_fun, ZMod.card]
    have hN1 : (1 : ℝ) ≤ w990750 := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne w990750)
    have w308160 : 0 ≤ Real.log w990750 := Real.log_nonneg hN1
    calc w357961.w080701.H X ≤ Real.log (Fintype.card (w799124 ({0} : Finset (w536022 κ 0 → ℤ)) w990750)) :=
          w340130 hX.1
      _ = κ * Real.log w990750 := by rw [hcard]; push_cast; rw [Real.log_pow]
      _ ≤ Θ * Θ := mul_le_mul hκ w327706 w308160 w423507
      _ = Θ ^ 2 := by ring
  obtain ⟨δ, w930953⟩ : ∃ δ : ℝ, δ = (sc.T)⁻¹ / (4 * m + 4) := ⟨_, rfl⟩
  have w944681 : (0 : ℝ) < 4 * m + 4 := by linarith
  have hδ : 0 < δ := by rw [w930953]; exact div_pos he0 w944681
  have w903400 : δ ≤ (sc.T)⁻¹ := by
    rw [w930953]; exact div_le_self he0.le (by linarith)
  have hδ₁ : δ ≤ 1 := w903400.trans (inv_le_one_of_one_le₀ (by linarith))
  have w708879 : (m : ℝ) * δ ≤ (sc.T)⁻¹ / 4 := by
    rw [w930953, mul_div_assoc', div_le_div_iff₀ w944681 (by norm_num)]
    nlinarith
  have hL : Real.log (Θ / δ) = Real.log Θ + Real.log (4 * m + 4) + Real.log sc.T := by
    have : Θ / δ = Θ * (4 * m + 4) / (sc.T)⁻¹ := by rw [w930953]; field_simp
    rw [this, Real.log_div (mul_pos w511562 w944681).ne' he0.ne', Real.log_mul w511562.ne' w944681.ne', Real.log_inv]
    ring
  have w691835 : Real.log Θ ≤ Θ - 1 := Real.log_le_sub_one_of_pos w511562
  have w040100 : Real.log (4 * m + 4) ≤ 4 * m + 4 - 1 := Real.log_le_sub_one_of_pos w944681
  have w671926 : 0 ≤ 1 + Real.log (Θ / δ) := by
    rw [hL]
    have := Real.log_nonneg hσ
    have := Real.log_nonneg (show (1 : ℝ) ≤ 4 * m + 4 by linarith)
    have := Real.log_nonneg (show (1 : ℝ) ≤ sc.T by linarith)
    linarith
  have hA : 1 + Real.log (Θ / δ) ≤ 7 * Θ := by rw [hL]; linarith
  have hr0 : 0 ≤ 20 * Θ * (1 + Real.log (Θ / δ)) := mul_nonneg (by linarith) w671926
  have w858070 : 20 * Θ * (1 + Real.log (Θ / δ)) ≤ 140 * Θ ^ 2 := by
    have := mul_le_mul_of_nonneg_left hA (by linarith : (0 : ℝ) ≤ 20 * Θ)
    nlinarith
  have w099861 : Θ ^ 8 ≤ (R : ℝ) / ϖ := by
    rw [le_div_iff₀ hϖ]
    have w462571 : Θ ^ 8 ≤ Θ ^ C := pow_le_pow_right₀ hσ hC
    have := mul_le_mul_of_nonneg_right w462571 hϖ.le
    linarith
  have w628269 : 560 * Θ ^ 3 ≤ Θ ^ 8 := by
    have h5 : (560 : ℝ) ≤ Θ ^ 5 := by
      have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 100) hΘ 5
      norm_num at this
      linarith
    calc 560 * Θ ^ 3 ≤ Θ ^ 5 * Θ ^ 3 := mul_le_mul_of_nonneg_right h5 (pow_nonneg w423507 3)
      _ = Θ ^ 8 := by ring
  have hr1 : 20 * Θ * (1 + Real.log (Θ / δ)) ≤ (R : ℝ) / ϖ := by nlinarith
  have hF : ∀ v, v477383.w790130 (w889322.smul (w364621 v) (v211162 (w := w) 0 v (w877402 ({0} : Finset (w536022 κ 0 → ℤ)) w990750)))
      ((w364621 v : ℝ) * ((0 : ℕ) * (20 * 1 * (1 + Real.log (1 / 1))))) ((w364621 v : ℝ) * ((0 : ℕ) * 1)) := fun v =>
    w920300.w098372.w262271 (w := w) (m := 0) v (w877402 ({0} : Finset (w536022 κ 0 → ℤ)) w990750) (w364621 v) le_rfl one_pos le_rfl
      (fun _ _ i hi => absurd hi (Nat.not_lt_zero i))
  refine ⟨fun v => ?_, fun v => ?_, ⟨R, ?_⟩⟩
  · intro X hX
    have w351557 : ((w364621 v : ℝ≥0) : ℝ) ≤ 4 := by cases v <;> norm_num [w364621]
    have hρ : ((w945523 m 0 v : ℝ≥0) : ℝ) ≤ m := by cases v <;> simp [w945523]
    obtain ⟨u₀, w407711, hd₀⟩ := hF v X hX
    obtain ⟨y, hy, w590547, -⟩ := w254753 w.w727006 (Z := fun o => id (X o)) hX.1 hσ hδ hδ₁ (hH X hX)
    refine ⟨u₀ ⊞₂ (w364621 v) • ((w945523 m 0 v) • y), ?_, ?_⟩
    · refine (w407711.box ((hy.range.smul (w945523 m 0 v)).smul (w364621 v))).mono ?_
      have k : ((w364621 v : ℝ≥0) : ℝ) * (((w945523 m 0 v : ℝ≥0) : ℝ) * (20 * Θ * (1 + Real.log (Θ / δ)))) ≤
          4 * (Θ * (140 * Θ ^ 2)) :=
        mul_le_mul w351557 (mul_le_mul (hρ.trans hm) w858070 hr0 w423507) (mul_nonneg (w945523 m 0 v).2 hr0) (by norm_num)
      simp only [Nat.cast_zero, zero_mul, mul_zero, zero_add]
      nlinarith
    · show dist _ ((w364621 v) • ((v211162 (w := w) 0 v (w877402 ({0} : Finset (w536022 κ 0 → ℤ)) w990750)).Y X ⊞₂
          (w945523 m 0 v) • w851296 w.A.tow058570 fun o => id (X o))) ≤ _
      rw [w903466.w658576]
      refine (w903466.w933315 _ _ _ _).trans ?_
      have e1 : dist u₀ ((w364621 v) • (v211162 (w := w) 0 v (w877402 ({0} : Finset (w536022 κ 0 → ℤ)) w990750)).Y X) ≤ 0 := by
        have := hd₀
        simp only [Nat.cast_zero, zero_mul, mul_zero] at this
        exact this
      have e2 : dist ((w364621 v) • ((w945523 m 0 v) • y)) ((w364621 v) • ((w945523 m 0 v) • w851296 w.A.tow058570 fun o => id (X o))) ≤
          ((w364621 v : ℝ≥0) : ℝ) * (((w945523 m 0 v : ℝ≥0) : ℝ) * δ) := by
        rw [w903466.v039638, w903466.v039638]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left w590547 (w945523 m 0 v).2) (w364621 v).2
      have k : ((w364621 v : ℝ≥0) : ℝ) * (((w945523 m 0 v : ℝ≥0) : ℝ) * δ) ≤ 4 * (m * δ) :=
        mul_le_mul w351557 (mul_le_mul_of_nonneg_right hρ hδ.le) (mul_nonneg (w945523 m 0 v).2 hδ.le) (by norm_num)
      linarith
  · intro X hX
    obtain ⟨u, hu, hd⟩ := hF v X hX
    refine ⟨u, hu.mono ?_, hd.trans ?_⟩
    · simp only [Nat.cast_zero, zero_mul, mul_zero]
      positivity
    · simp only [Nat.cast_zero, zero_mul, mul_zero]
      exact he0.le
  · intro X hX
    obtain ⟨y, hy, w590547, -⟩ := w254753 w.w727006 (Z := X) hX.1 hσ hδ hδ₁ (hH X hX)
    refine ⟨(1 : ℝ≥0) • y, (hy.range.smul 1).mono ?_, ?_⟩
    · rw [NNReal.coe_one, one_mul]; exact hr1
    · show dist _ ((1 : ℝ≥0) • w851296 w.A.tow058570 X) ≤ _
      rw [w903466.v039638, NNReal.coe_one, one_mul]
      exact w590547.trans w903400

end w920300.v193216.w058697.w964673
