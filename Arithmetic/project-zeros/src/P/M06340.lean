module

public import P.M57269

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace w920300

open w883580 w883580.Field w357961 w357961.w080701 w903466

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace w745168

theorem w369040 :
    ∀ (β₀ A a : ℝ) (K₀ Q cH : ℕ), ∃ c₀ : ℕ, ∀ w402844 : ℕ, c₀ ≤ w402844 → ∀ (w908345 w066321 c : ℕ) (B : ℝ), ∃ x₀ : ℝ,
    ∀ (w231743 : w177254 L β₀ A a c B) (R : w497097 w231743 K₀ Q cH w908345 w402844 w066321), x₀ ≤ w231743.x →
    w231743.x ^ a ≤ R.Z ∧
      w231743.x ^ (-A) * Real.sqrt w231743.N + w231743.N * (R.sc'.e * R.sc'.T ^ 2) ≤
        2 * w231743.x ^ (-12 : ℝ) * Real.sqrt (w231743.x * w231743.I) := by
  intro β₀ A a K₀ Q cH
  refine ⟨0, fun w402844 _ w908345 w066321 c B => ⟨1, fun w231743 R hx => ?_⟩⟩
  have hx1 : (1 : ℝ) ≤ w231743.x := hx
  have hx0 : (0 : ℝ) < w231743.x := by linarith
  have ha := R.w128842
  have hA := R.w904357
  have w094685 : (1 : ℝ) ≤ (R.q₀ : ℝ) ^ (10 * Fintype.card (L ≃ₐ[ℚ] L)) :=
    one_le_pow₀ (by exact_mod_cast R.w639599.one_lt.le)
  have hP0 : 0 ≤ w231743.x ^ (4 * (a + 30)) := Real.rpow_nonneg hx0.le _
  have w931850 : w231743.x ^ (4 * (a + 30)) ≤ R.Z := by
    have := R.w357577
    nlinarith
  have w512847 := R.w472339
  refine ⟨(Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)).trans w931850, ?_⟩
  have hN : (w231743.N : ℝ) ≤ w231743.x * w231743.I := by
    have h1 : (Finset.univ : Finset (Fin w231743.N)).card =
        ∑ b : Fin w231743.I, (Finset.univ.filter fun ν => w231743.w683382 ν = b).card :=
      Finset.card_eq_sum_card_fiberwise (by intro _ _; exact Finset.mem_univ _)
    rw [Finset.card_univ, Fintype.card_fin] at h1
    rw [h1]
    push_cast
    calc ∑ b : Fin w231743.I, ((Finset.univ.filter fun ν => w231743.w683382 ν = b).card : ℝ)
        ≤ ∑ _b : Fin w231743.I, w231743.x := Finset.sum_le_sum fun b _ => w231743.w335799 b
      _ = w231743.x * w231743.I := by simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
  have hsN : Real.sqrt w231743.N ≤ Real.sqrt (w231743.x * w231743.I) := Real.sqrt_le_sqrt hN
  set s := Real.sqrt (w231743.x * w231743.I) with hs
  set t := Real.sqrt (w231743.N : ℝ) with ht
  have w846707 : 0 ≤ t := Real.sqrt_nonneg _
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have w654578 : t * t = w231743.N := Real.mul_self_sqrt (Nat.cast_nonneg _)
  have hxm : 0 ≤ w231743.x ^ (-12 : ℝ) := Real.rpow_nonneg hx0.le _
  have hxA : w231743.x ^ (-A) ≤ w231743.x ^ (-12 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
  have t1 : w231743.x ^ (-A) * t ≤ w231743.x ^ (-12 : ℝ) * s := mul_le_mul hxA hsN w846707 hxm
  have hT' := R.sc'.w487912
  have w735590 : 0 < R.sc'.T := by linarith
  have w857782 : (1 : ℝ) ≤ R.sc'.T := by linarith
  have w251034 : w908345 ≠ 0 := by
    rintro rfl
    rw [R.w120267, pow_zero] at hT'
    norm_num at hT'
  have hZT : R.Z ≤ R.sc'.T := by
    rw [R.w120267]
    exact le_self_pow₀ (by linarith) w251034
  have w247349 : 0 < R.Z := by linarith
  have w077315 : 0 < R.Z ^ 2 := pow_pos w247349 2
  have w251178 : R.sc'.e * R.sc'.T ^ 2 ≤ 1 / R.Z ^ 2 := by
    rw [R.e'_eq, inv_mul_eq_div, div_le_div_iff₀ (pow_pos w735590 _) w077315]
    have h4 : R.sc'.T ^ 4 ≤ R.sc'.T ^ R.w229224 := pow_le_pow_right₀ w857782 R.w351637
    have hZ2 : R.Z ^ 2 ≤ R.sc'.T ^ 2 := pow_le_pow_left₀ w247349.le hZT 2
    calc R.sc'.T ^ 2 * R.Z ^ 2 ≤ R.sc'.T ^ 2 * R.sc'.T ^ 2 :=
          mul_le_mul_of_nonneg_left hZ2 (pow_pos w735590 _).le
      _ = R.sc'.T ^ 4 := by ring
      _ ≤ 1 * R.sc'.T ^ R.w229224 := by rw [one_mul]; exact h4
  have w984532 := w231743.w880545
  have w682630 : 1 ≤ w231743.x ^ a := Real.one_le_rpow hx1 ha
  have w161048 : t ≤ 2 * w231743.x ^ a := by nlinarith [sq_nonneg (t - 1)]
  have w036682 : 2 * w231743.x ^ a ≤ w231743.x ^ (-12 : ℝ) * R.Z ^ 2 := by
    have e1 : w231743.x ^ (-12 : ℝ) * w231743.x ^ (4 * (a + 30)) = w231743.x ^ (4 * (a + 30) - 12) := by
      rw [← Real.rpow_add hx0]
      congr 1
      ring
    have h2 : w231743.x ^ a ≤ w231743.x ^ (4 * (a + 30) - 12) :=
      Real.rpow_le_rpow_of_exponent_le hx1 (by linarith)
    have hZ2 : 100 * w231743.x ^ (4 * (a + 30)) ≤ R.Z ^ 2 := by nlinarith
    calc 2 * w231743.x ^ a ≤ 100 * w231743.x ^ (4 * (a + 30) - 12) := by linarith
      _ = w231743.x ^ (-12 : ℝ) * (100 * w231743.x ^ (4 * (a + 30))) := by rw [← e1]; ring
      _ ≤ w231743.x ^ (-12 : ℝ) * R.Z ^ 2 := mul_le_mul_of_nonneg_left    hZ2 hxm
  have t2 : (w231743.N : ℝ) * (R.sc'.e * R.sc'.T ^ 2) ≤ w231743.x ^ (-12 : ℝ) * s := by
    calc (w231743.N : ℝ) * (R.sc'.e * R.sc'.T ^ 2) ≤ w231743.N * (1 / R.Z ^ 2) :=
          mul_le_mul_of_nonneg_left w251178 (Nat.cast_nonneg _)
      _ = t * t / R.Z ^ 2 := by rw [w654578]; ring
      _ ≤ s * (w231743.x ^ (-12 : ℝ) * R.Z ^ 2) / R.Z ^ 2 :=
          div_le_div_of_nonneg_right (mul_le_mul hsN (w161048.trans w036682) w846707 hs0) w077315.le
      _ = w231743.x ^ (-12 : ℝ) * s := by rw [mul_div_assoc, mul_div_cancel_right₀ _ w077315.ne']; ring
  linarith

end w745168

end w920300
