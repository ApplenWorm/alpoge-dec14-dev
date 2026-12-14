module

public import P.M11976

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace w920300.w953319

open w883580 w883580.Field

section w845197

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

omit [IsGalois ℚ L] in
theorem w008469 (c : L ≃ₐ[ℚ] L) (p : ℕ) : 0 ≤ w761053 L c p := by
  unfold w761053
  split_ifs <;> positivity

omit [IsGalois ℚ L] in
theorem w425270 (c : L ≃ₐ[ℚ] L) (p : ℕ) : w761053 L c p ≤ 1 := by
  unfold w761053
  split_ifs
  · rcases finite_or_infinite
        {P : Ideal (𝓞 L) // P ∈ (Ideal.span {(p : ℤ)}).primesOver (𝓞 L)} with hf | hf
    · apply div_le_one_of_le₀ _ (Nat.cast_nonneg _)
      have hinj := Nat.card_le_card_of_injective
        (fun x : {P : Ideal (𝓞 L) // P ∈ (Ideal.span {(p : ℤ)}).primesOver (𝓞 L) ∧
            IsArithFrobAt ℤ c P} => (⟨x.1, x.2.1⟩ : {P : Ideal (𝓞 L) // P ∈ (Ideal.span {(p : ℤ)}).primesOver (𝓞 L)}))
        (fun x y h => Subtype.ext (by simpa using congrArg Subtype.val h))
      exact_mod_cast hinj
    · rw [Nat.card_eq_zero_of_infinite (α := {P : Ideal (𝓞 L) // P ∈ (Ideal.span {(p : ℤ)}).primesOver (𝓞 L)})]
      simp
  · norm_num

end w845197

theorem w334448 (n C : ℝ) (hn : 1 ≤ n) : ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X → 1 ≤ X ∧
    (Real.sqrt (2 * X) + 1) * (Real.log (2 * X) / Real.log 2) * (Real.log (2 * X) * n) +
      C * ((2 * X) ^ (9 / 10 : ℝ) + X ^ (9 / 10 : ℝ)) < X / n := by
  set M := 400 * n + 2 * |C| with hM
  have w646646 : 0 ≤ M := by positivity
  refine ⟨max 1 ((2 * M * n + 1) ^ (10 : ℝ)), fun X hX => ?_⟩
  have hX1 : 1 ≤ X := le_trans (le_max_left _ _) hX
  have w966046 : 0 < X := by linarith
  refine ⟨hX1, ?_⟩
  have hy1 : 1 ≤ 2 * X := by linarith
  have hy0 : 0 < 2 * X := by linarith
  have ha0 : 0 ≤ (2 * X) ^ (1 / 10 : ℝ) := Real.rpow_nonneg hy0.le _
  have w055743 : 0 ≤ (2 * X) ^ (1 / 2 : ℝ) := Real.rpow_nonneg hy0.le _
  have w463900 : Real.log (2 * X) ≤ 10 * (2 * X) ^ (1 / 10 : ℝ) := by
    have := Real.log_le_rpow_div hy0.le (by norm_num : (0 : ℝ) < 1 / 10)
    have e : (2 * X) ^ (1 / 10 : ℝ) / (1 / 10) = 10 * (2 * X) ^ (1 / 10 : ℝ) := by ring
    linarith
  have w823810 : 0 ≤ Real.log (2 * X) := Real.log_nonneg hy1
  have w667311 : (1 / 2 : ℝ) ≤ Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have w209183 : 0 < Real.log 2 := by linarith
  have w157548 : Real.log (2 * X) / Real.log 2 ≤ 20 * (2 * X) ^ (1 / 10 : ℝ) := by
    rw [div_le_iff₀ w209183]
    nlinarith [mul_nonneg (sub_nonneg.2 w667311) ha0]
  have hsq : Real.sqrt (2 * X) + 1 ≤ 2 * (2 * X) ^ (1 / 2 : ℝ) := by
    rw [Real.sqrt_eq_rpow]
    have := Real.one_le_rpow hy1 (by norm_num : (0 : ℝ) ≤ 1 / 2)
    linarith
  have h1 : (Real.sqrt (2 * X) + 1) * (Real.log (2 * X) / Real.log 2) ≤
      (2 * (2 * X) ^ (1 / 2 : ℝ)) * (20 * (2 * X) ^ (1 / 10 : ℝ)) :=
    mul_le_mul hsq w157548 (div_nonneg w823810 w209183.le) (by positivity)
  have h2 : Real.log (2 * X) * n ≤ 10 * (2 * X) ^ (1 / 10 : ℝ) * n :=
    mul_le_mul_of_nonneg_right w463900 (by linarith)
  have hR : (Real.sqrt (2 * X) + 1) * (Real.log (2 * X) / Real.log 2) * (Real.log (2 * X) * n) ≤
      (2 * (2 * X) ^ (1 / 2 : ℝ)) * (20 * (2 * X) ^ (1 / 10 : ℝ)) *
        (10 * (2 * X) ^ (1 / 10 : ℝ) * n) :=
    mul_le_mul h1 h2 (mul_nonneg w823810 (by linarith)) (by positivity)
  have hba : (2 * X) ^ (1 / 2 : ℝ) * (2 * X) ^ (1 / 10 : ℝ) * (2 * X) ^ (1 / 10 : ℝ) =
      (2 * X) ^ (7 / 10 : ℝ) := by
    rw [← Real.rpow_add hy0, ← Real.rpow_add hy0]
    norm_num
  have w742092 : (2 * X) ^ (7 / 10 : ℝ) ≤ (2 * X) ^ (9 / 10 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hy1 (by norm_num)
  have hR' : (Real.sqrt (2 * X) + 1) * (Real.log (2 * X) / Real.log 2) * (Real.log (2 * X) * n) ≤
      400 * n * (2 * X) ^ (9 / 10 : ℝ) := by
    have e : (2 * (2 * X) ^ (1 / 2 : ℝ)) * (20 * (2 * X) ^ (1 / 10 : ℝ)) *
        (10 * (2 * X) ^ (1 / 10 : ℝ) * n) =
        400 * n * ((2 * X) ^ (1 / 2 : ℝ) * (2 * X) ^ (1 / 10 : ℝ) * (2 * X) ^ (1 / 10 : ℝ)) := by ring
    rw [e, hba] at hR
    nlinarith
  have w178158 : X ^ (9 / 10 : ℝ) ≤ (2 * X) ^ (9 / 10 : ℝ) :=
    Real.rpow_le_rpow w966046.le (by linarith) (by norm_num)
  have w274140 : 0 < X ^ (9 / 10 : ℝ) := Real.rpow_pos_of_pos w966046 _
  have hC : C * ((2 * X) ^ (9 / 10 : ℝ) + X ^ (9 / 10 : ℝ)) ≤ 2 * |C| * (2 * X) ^ (9 / 10 : ℝ) := by
    have := mul_le_mul_of_nonneg_right (le_abs_self C)
      (by positivity : (0 : ℝ) ≤ (2 * X) ^ (9 / 10 : ℝ) + X ^ (9 / 10 : ℝ))
    nlinarith [abs_nonneg C]
  have w885306 : (2 * X) ^ (9 / 10 : ℝ) ≤ 2 * X ^ (9 / 10 : ℝ) := by
    rw [Real.mul_rpow (by norm_num) w966046.le]
    have : (2 : ℝ) ^ (9 / 10 : ℝ) ≤ 2 := by
      have := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (by norm_num : (9 / 10 : ℝ) ≤ 1)
      simpa using this
    exact mul_le_mul_of_nonneg_right this w274140.le
  have w446516 : (Real.sqrt (2 * X) + 1) * (Real.log (2 * X) / Real.log 2) * (Real.log (2 * X) * n) +
      C * ((2 * X) ^ (9 / 10 : ℝ) + X ^ (9 / 10 : ℝ)) ≤ 2 * M * X ^ (9 / 10 : ℝ) := by
    have : (400 * n + 2 * |C|) * (2 * X) ^ (9 / 10 : ℝ) ≤ (400 * n + 2 * |C|) * (2 * X ^ (9 / 10 : ℝ)) :=
      mul_le_mul_of_nonneg_left w885306 (by positivity)
    rw [hM]
    nlinarith
  have w432456 : 2 * M * n + 1 ≤ X ^ (1 / 10 : ℝ) := by
    have hle : (2 * M * n + 1) ^ (10 : ℝ) ≤ X := le_trans (le_max_right _ _) hX
    have := Real.rpow_le_rpow (by positivity) hle (by norm_num : (0 : ℝ) ≤ 1 / 10)
    rw [show (1 / 10 : ℝ) = (10 : ℝ)⁻¹ by norm_num,
      Real.rpow_rpow_inv (by positivity) (by norm_num)] at this
    rwa [show ((10 : ℝ)⁻¹) = 1 / 10 by norm_num] at this
  have hsplit : X = X ^ (1 / 10 : ℝ) * X ^ (9 / 10 : ℝ) := by
    rw [← Real.rpow_add w966046]
    norm_num
  have w036682 : 2 * M * n * X ^ (9 / 10 : ℝ) < X := by
    have := mul_le_mul_of_nonneg_right w432456 w274140.le
    nlinarith
  have w143865 : 0 < n := by linarith
  rw [lt_div_iff₀ w143865]
  nlinarith

end w920300.w953319
