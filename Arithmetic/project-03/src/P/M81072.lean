module
public import P.M01166

public section

namespace w439130.w250134.v370472

open Real

private theorem w292817 : w838689 := by
  intro k lam δ J hk hδ w513829 w605702
  have hk' : (0 : ℝ) < 2 * k := by positivity
  have w740422 : 0 < lam := (exp_pos _).trans_le w605702
  have hL : δ * J ≤ log lam := by rwa [← log_exp (δ * J), log_le_log_iff (exp_pos _) w740422]
  set r := exp (log lam / (2 * k)) with hr
  have hr1 : 1 ≤ r := one_le_exp (div_nonneg ((mul_nonneg hδ.le w513829).trans hL) hk'.le)
  have w399598 : r ^ (2 * k) = lam := by
    rw [hr, ← exp_nat_mul, Nat.cast_mul, Nat.cast_ofNat, mul_div_cancel₀ _ hk'.ne', exp_log w740422]
  have hrq : r ≤ ⌈r⌉₊ := Nat.le_ceil r
  have w094685 : (1 : ℝ) ≤ ⌈r⌉₊ := hr1.trans hrq
  have w142431 : δ * J / (2 * k) ≤ log ⌈r⌉₊ := by
    calc δ * J / (2 * k) ≤ log lam / (2 * k) := div_le_div_of_nonneg_right hL hk'.le
      _ = log r := (log_exp _).symm
      _ ≤ log ⌈r⌉₊ := log_le_log (by positivity) hrq
  refine ⟨⌈r⌉₊, by exact_mod_cast w094685, ?_, ?_, w142431, fun C₀ hC₀ => ?_⟩
  · rw [← w399598]
    exact pow_le_pow_left₀ (by positivity) hrq _
  · calc (⌈r⌉₊ : ℝ) ^ (2 * k) ≤ (2 * r) ^ (2 * k) :=
          pow_le_pow_left₀ (by positivity) ((Nat.ceil_lt_add_one (by positivity)).le.trans
            (by linarith)) _
      _ = 4 ^ k * lam := by rw [mul_pow, w399598, pow_mul]; norm_num
  · have w190203 : (0 : ℝ) < ⌈r⌉₊ := zero_lt_one.trans_le w094685
    set A := ⌈2 * k * C₀ / δ⌉₊
    have hA : 2 * k * C₀ / δ ≤ A := Nat.le_ceil _
    calc exp (C₀ * J) = exp (2 * k * C₀ / δ * (δ * J / (2 * k))) := by
          congr 1; field_simp
      _ ≤ exp (A * log ⌈r⌉₊) := exp_le_exp.2 (mul_le_mul hA w142431 (by positivity)
          (by positivity))
      _ = (⌈r⌉₊ : ℝ) ^ A := by rw [exp_nat_mul, exp_log w190203]

private theorem w451878 : w722236 := by
  intro k δ J hk w513829
  have hk' : (0 : ℝ) < 4 * k := by positivity
  set F := exp (δ * J / (4 * k)) with hF
  have w392273 : 2 ≤ F := by
    rw [hF, ← exp_log (two_pos : (0 : ℝ) < 2)]
    exact exp_le_exp.2 ((le_div_iff₀ hk').2 (by linarith))
  have w222026 : F ^ (4 * k) = exp (δ * J) := by
    rw [hF, ← exp_nat_mul, Nat.cast_mul, Nat.cast_ofNat, mul_div_cancel₀ _ hk'.ne']
  have w205586 : F ≤ ⌊F ^ 2⌋₊ := by
    have := Nat.lt_floor_add_one (F ^ 2)
    nlinarith
  have w674725 : (⌊F ^ 2⌋₊ : ℝ) ≤ F ^ 2 := Nat.floor_le (by positivity)
  refine ⟨⌊F ^ 2⌋₊, by exact_mod_cast w392273.trans w205586, w205586, ?_, ?_⟩
  · rw [← w222026, show 4 * k = 2 * (2 * k) by ring, pow_mul F]
    exact pow_le_pow_left₀ (by positivity) w674725 _
  · rw [← w222026]
    exact pow_le_pow_left₀ (by positivity) w205586 _

theorem w411637 : w240471 := ⟨w292817, w451878⟩

end w439130.w250134.v370472
