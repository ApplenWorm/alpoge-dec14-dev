import P.M11240

noncomputable section

open MeasureTheory Metric Set

namespace w439130.w772194.w438592.w107505.w496423

open w439130.w772194

private theorem w970712 {n : ℕ} (y : v506607 n) : ‖y‖ ^ 2 ≤ w142498 y := by
  have h0 : 0 ≤ w142498 y := Finset.sum_nonneg fun j _ => sq_nonneg _
  have hle : ‖y‖ ≤ Real.sqrt (w142498 y) := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun j => ?_
    apply Real.le_sqrt_of_sq_le
    exact Finset.single_le_sum (f := fun i => ‖y i‖ ^ 2) (fun i _ => sq_nonneg _) (Finset.mem_univ j)
  calc ‖y‖ ^ 2 ≤ Real.sqrt (w142498 y) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hle 2
    _ = w142498 y := Real.sq_sqrt h0

private theorem w364017 (n : ℕ) : Module.finrank ℝ (v506607 n) = 2 * n := by
  rw [Module.finrank_pi_fintype]
  simp [Complex.finrank_real_complex, mul_comm]

theorem w717156 {n : ℕ} {s : ℝ} (hs0 : 0 ≤ s) (hs : s < n) :
    ∫⁻ y in ball (0 : v506607 n) 1, ENNReal.ofReal (w142498 y ^ (-s)) < ⊤ := by
  have hn : 1 ≤ n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; simp at hs; linarith
    · exact h
  have hd : 1 ≤ Module.finrank ℝ (v506607 n) := by rw [w364017]; omega
  have hα : 2 * s < (Module.finrank ℝ (v506607 n) : ℝ) := by
    rw [w364017]; push_cast; linarith
  have hcont : Continuous fun y : v506607 n => w142498 y := by
    unfold w142498; fun_prop
  have hmeas : AEStronglyMeasurable (fun y : v506607 n => w142498 y ^ (-s)) volume :=
    (hcont.measurable.pow_const (-s)).aestronglyMeasurable
  have hbound : ∀ᵐ x ∂(volume.restrict (ball (0 : v506607 n) 1)),
      ‖w142498 x ^ (-s)‖ ≤ 1 * ‖x‖ ^ (-(2 * s)) := by
    refine Filter.Eventually.of_forall fun x => ?_
    have h0 : 0 ≤ w142498 x := Finset.sum_nonneg fun j _ => sq_nonneg _
    rw [Real.norm_of_nonneg (Real.rpow_nonneg h0 _), one_mul]
    rcases eq_or_lt_of_le (norm_nonneg x) with hx | hx
    · have hx0 : x = 0 := norm_eq_zero.1 hx.symm
      subst hx0
      have : w142498 (0 : v506607 n) = 0 := by simp [w142498]
      rw [this, norm_zero]
      rcases eq_or_lt_of_le hs0 with h | h
      · subst h; simp
      · rw [Real.zero_rpow (by linarith), Real.zero_rpow (by linarith)]
    · have h2 : ‖x‖ ^ (-(2 * s)) = (‖x‖ ^ 2) ^ (-s) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
        congr 1; push_cast; ring
      rw [h2]
      exact Real.rpow_le_rpow_of_nonpos (by positivity) (w970712 x) (by linarith)
  have hint : IntegrableOn (fun y : v506607 n => w142498 y ^ (-s)) (ball 0 1) volume :=
    integrableOn_ball_of_norm_le_rpow hd hα hbound hmeas
  exact hint.lintegral_lt_top

end w439130.w772194.w438592.w107505.w496423
