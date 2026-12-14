import P.M70776

noncomputable section
namespace w439130.E.w178017

theorem w467488 (u : ℝ) (hu : 0 ≤ u) : u ^ 2 ≤ Real.exp u := by
  have h1 : u ≤ Real.exp (u / 2) := by
    have := Real.quadratic_le_exp_of_nonneg (x := u / 2) (by linarith)
    nlinarith [sq_nonneg (u - 2)]
  have h2 : Real.exp u = Real.exp (u / 2) ^ 2 := by
    rw [sq, ← Real.exp_add, add_halves]
  rw [h2]
  exact pow_le_pow_left₀ hu h1 2

theorem w237565 (t : ℝ) (K : ℕ) (hK : (K : ℝ) ^ 2 ≤ t) : t ^ K ≤ Real.exp t := by
  have w846707 : 0 ≤ t := le_trans (sq_nonneg _) hK
  rcases Nat.eq_zero_or_pos K with h0 | hpos
  · rw [h0, pow_zero]
    exact Real.one_le_exp w846707
  · have hk : (1 : ℝ) ≤ K := by exact_mod_cast hpos
    have w532320 : (0 : ℝ) < K := by linarith
    have hku : (K : ℝ) * (t / K) = t := by field_simp
    have hu : (K : ℝ) ≤ t / K := by
      rw [le_div_iff₀ w532320]; nlinarith
    have hu0 : 0 ≤ t / K := by linarith
    calc t ^ K = ((K : ℝ) * (t / K)) ^ K := by rw [hku]
      _ ≤ ((t / K) ^ 2) ^ K := pow_le_pow_left₀ (by positivity) (by nlinarith) K
      _ ≤ (Real.exp (t / K)) ^ K := pow_le_pow_left₀ (by positivity) (w467488 _ hu0) K
      _ = Real.exp t := by rw [← Real.exp_nat_mul, hku]

theorem w755538 : (1 : ℝ) ≤ Real.log 3 := by
  have he : Real.exp 1 ≤ 3 := by
    have := Real.exp_one_lt_d9
    norm_num at this ⊢
    linarith
  have := Real.log_le_log (Real.exp_pos 1) he
  rwa [Real.log_exp] at this

theorem w866749 : w430242 := by
  intro M n J w513829
  have w870891 : (3 : ℝ) ^ w634755 M n ≤ J := by
    have h := w513829
    unfold w756613 at h
    push_cast at h
    exact h
  have w281186 : 0 < J := lt_of_lt_of_le (by positivity) w870891
  have w317100 := w755538
  have w726349 : (w634755 M n : ℝ) = (w468998 M n : ℝ) ^ 2 + 10 ^ 6 * ((w487940 M n : ℝ) + 1) ^ 3 + (w355463 M n : ℝ)
      + 11 * (n : ℝ) + 20 + 10 ^ 30 := by
    simp only [w634755]; push_cast; ring
  have w733085 : (w634755 M n : ℝ) ≤ Real.log J := by
    have h1 : Real.log ((3 : ℝ) ^ w634755 M n) ≤ Real.log J := Real.log_le_log (by positivity) w870891
    rw [Real.log_pow] at h1
    have : (0 : ℝ) ≤ w634755 M n := Nat.cast_nonneg _
    nlinarith
  have hJt : J = Real.exp (Real.log J) := (Real.exp_log w281186).symm
  have hK2 : (0 : ℝ) ≤ (w468998 M n : ℝ) ^ 2 := by positivity
  have w078760 : (0 : ℝ) ≤ 10 ^ 6 * ((w487940 M n : ℝ) + 1) ^ 3 := by positivity
  have w819175 : (0 : ℝ) ≤ (w355463 M n : ℝ) := Nat.cast_nonneg _
  have w143865 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg _
  have w404670 : w744651 ≤ Real.log J := by unfold w744651; linarith
  have w348468 : (10 : ℝ) ^ 30 ≤ Real.log J := w404670
  have w038255 : (1 : ℝ) ≤ Real.log J := by linarith
  have w611488 : Real.log J ^ w468998 M n ≤ J := by
    rw [hJt, Real.log_exp]
    exact w237565 _ _ (by linarith)
  have hmono : ∀ a : ℕ, a ≤ w468998 M n → Real.log J ^ a ≤ J := fun a ha =>
    le_trans (pow_le_pow_right₀ w038255 ha) w611488
  have hbc : w188202 M n * w333408 n ≤ w468998 M n := by unfold w468998; omega
  have hCK : w355463 M n ≤ w468998 M n := by unfold w468998; omega
  have w791419 : 10 * (w188202 M n + 30) ≤ w468998 M n := by unfold w468998; omega
  refine ⟨w404670, by linarith, hmono _ hbc, fun c₀ hc₀ => ?_⟩
  have w906024 : (20 : ℝ) ≤ J := by
    have := Real.add_one_le_exp (Real.log J)
    rw [← hJt] at this
    linarith
  have hb20 : 20 ≤ w188202 M n := by
    have h1 : 1 ≤ 1755 ^ n := Nat.one_le_pow _ _ (by norm_num)
    have h2 : 10 ≤ w487940 M n := le_trans (le_max_right n 10) (le_max_left _ _)
    unfold w188202; omega
  have w426712 : (M : ℝ) ≤ (w487940 M n : ℝ) := by exact_mod_cast le_max_right (max n 10) M
  have hx0 : (0 : ℝ) ≤ (w487940 M n : ℝ) := Nat.cast_nonneg _
  have w978027 : (w487940 M n : ℝ) ≤ 10 ^ 6 * ((w487940 M n : ℝ) + 1) ^ 3 := by
    nlinarith [pow_nonneg hx0 3, sq_nonneg (w487940 M n : ℝ)]
  have w654578 : Real.log J ≤ Real.log J ^ 2 := by nlinarith
  exact ⟨le_rfl, w906024, hb20, ⟨by linarith, by linarith, by linarith⟩, hmono _ hCK, hmono _ w791419⟩

end w439130.E.w178017
