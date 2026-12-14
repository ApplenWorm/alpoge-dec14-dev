import P.M08416
import P.M10255
import P.M52525

open scoped BigOperators
noncomputable section
namespace w439130.Flat
open w357961 NumberField v896959 w439130.w906888 Module
open w439130.w906888.w735106.v105787.w147839 (w174658 w212577)

theorem w766493 : w121825 := by
  intro w184031 w550553 F _ _ n hn
  obtain ⟨hL, w989617, w317100, -, -⟩ := w439130.w906888.w042895.v999155.w570291 F
  unfold w439130.w906888.w042895.v999155.w422681 w439130.w906888.w042895.v999155.w717789 at w317100
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hdisc : (0 : ℝ) < |(discr F : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr (discr_ne_zero F))
  have hD0 : differentIdeal ℤ (𝓞 F) ≠ ⊥ := differentIdeal_ne_bot
  set I : FractionalIdeal (nonZeroDivisors (𝓞 F)) F := (differentIdeal ℤ (𝓞 F) : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) with hI
  have hI0 : I ≠ 0 := by rw [hI, Ne, FractionalIdeal.coeIdeal_eq_zero]; exact hD0
  have w718289 : (finrank ℚ F : ℝ) * w836812 F = Real.log |(discr F : ℝ)| := by
    unfold w836812; field_simp
  have hnorm : ((FractionalIdeal.absNorm I : ℚ) : ℝ) ≤ ∏ w : InfinitePlace F, Real.exp (w836812 F) ^ w.mult := by
    rw [Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq, ← Real.exp_nat_mul, w718289, Real.exp_log hdisc, hI,
      FractionalIdeal.coeIdeal_absNorm, absNorm_differentIdeal F (𝓞 F)]
    simp [Nat.cast_natAbs]
  obtain ⟨w390726, w476261, w252856⟩ := w550553 F I (fun _ => Real.exp (w836812 F)) hI0 (fun _ => Real.exp_pos _) hnorm
  obtain ⟨δ, w321252, rfl⟩ := (FractionalIdeal.mem_coeIdeal _).mp w476261
  have hμ : 0 < w640820 F := by linarith
  have w522544 : δ ≠ 0 := by
    rintro rfl
    obtain ⟨σ⟩ : Nonempty (F →+* ℂ) := inferInstance
    have h := (w252856 (InfinitePlace.mk σ)).1
    rw [map_zero, map_zero] at h
    have : 0 < w640820 F * Real.exp (w836812 F) := mul_pos hμ (Real.exp_pos _)
    linarith
  set B : ℝ := 3 * w640820 F * Real.exp (w836812 F) with w332491
  have hB1 : 1 ≤ B := by
    have : 1 ≤ Real.exp (w836812 F) := Real.one_le_exp hL
    rw [w332491]; nlinarith
  have hm : (1 : ℝ) ≤ (n : ℝ) ^ 3 := one_le_pow₀ (Nat.one_le_cast.mpr hn)
  have hlh : w168457 (δ ^ n ^ 3) ≤ (n : ℝ) ^ 3 * (Real.log (3 * w640820 F) + w836812 F) := by
    have h := w212577 (x := δ ^ n ^ 3) (one_le_pow₀ hB1 : 1 ≤ B ^ n ^ 3)
      (w174658 (x := ((δ ^ n ^ 3 : 𝓞 F) : F)) fun w => ?_)
    · rw [Real.log_pow, w332491, Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp] at h
      push_cast at h
      exact h
    · change w (algebraMap (𝓞 F) F (δ ^ n ^ 3)) ≤ B ^ n ^ 3
      rw [map_pow]
      calc w (algebraMap (𝓞 F) F δ ^ n ^ 3) = w (algebraMap (𝓞 F) F δ) ^ n ^ 3 := w.1.map_pow _ _
        _ ≤ B ^ n ^ 3 := pow_le_pow_left₀ (AbsoluteValue.nonneg _ _) (w252856 w).2 _
  refine ⟨δ ^ n ^ 3, pow_ne_zero _ w522544, fun x => w184031 F n δ x w321252, ?_, ?_⟩
  · unfold w399445
    have hl : 0 ≤ Real.log (finrank ℚ F) := Real.log_nonneg (by linarith [show (1 : ℝ) ≤ finrank ℚ F by exact_mod_cast Module.finrank_pos])
    set m : ℝ := (n : ℝ) ^ 3
    have h1 : m * Real.log (3 * w640820 F) ≤ m * (2 * (1 + Real.log (finrank ℚ F) + w836812 F)) :=
      mul_le_mul_of_nonneg_left w317100 (by linarith)
    have h2 : 2 * (1 + Real.log (finrank ℚ F) + w836812 F) ≤ m * (2 * (1 + Real.log (finrank ℚ F) + w836812 F)) :=
      le_mul_of_one_le_left (by linarith) hm
    have h3 : 0 ≤ m * Real.log (finrank ℚ F) := mul_nonneg (by linarith) hl
    have h4 : 0 ≤ m * Real.log (finrank ℚ F) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
    have h5 : 0 ≤ m * w836812 F := mul_nonneg (by linarith) hL
    nlinarith
  · unfold w399445
    have hl : 0 ≤ Real.log (finrank ℚ F) := Real.log_nonneg (by exact_mod_cast Module.finrank_pos)
    have hX : 1 ≤ (1 + Real.log (finrank ℚ F)) ^ 2 + w836812 F := by nlinarith
    have := one_le_mul_of_one_le_of_one_le hm hX
    nlinarith

end w439130.Flat
