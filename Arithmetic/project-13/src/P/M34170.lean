import P.M89925
import P.M02278

open scoped BigOperators
noncomputable section
namespace w439130.w949381

theorem w384700 (k s : ℕ) (hk : 1 ≤ k) :
    w864701 k s = 1 / ((960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1) : ℕ) : ℝ) := by
  have w532320 : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  have hr : w164545 k / (k : ℝ) ^ 2 = 1 / (12 * (k : ℝ) ^ 4) := by unfold w164545; field_simp
  unfold w864701 w591178 w443216
  rw [if_neg one_ne_zero, hr, div_pow, one_pow]
  unfold w164545
  push_cast
  field_simp
  ring

theorem w199494 (k s : ℕ) (hk : 1 ≤ k) : 2 ≤
    960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1) := by
  have h1 : 1 ≤ k ^ 4 := Nat.one_le_pow _ _ hk
  have h2 : 2 ≤ k ^ 2 + k := by nlinarith
  have h3 : 1 ≤ (12 * k ^ 4) ^ (s - 1) := Nat.one_le_pow _ _ (by omega)
  calc 2 ≤ 960 * 1 * 2 * 1 := by norm_num
    _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul le_rfl h1) h2) h3

theorem w532432 (k s : ℕ) (hk : 1 ≤ k) :
    w285131 k s = k * (960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1)) := by
  unfold w285131
  rw [w384700 k s hk, one_div, div_inv_eq_mul, ← Nat.cast_mul, Nat.ceil_natCast]

theorem w246053 (k s : ℕ) (hk : 1 ≤ k) (hs : s ≤ k) : w197929 k s 0 < 1 := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have w532320 : (0 : ℝ) < k := by linarith
  have hq : 0 < w443216 k := by unfold w443216; positivity
  have w795422 : w164545 k / (k : ℝ) ^ 2 = 1 / (12 * (k : ℝ) ^ 4) := by unfold w164545; field_simp
  have hr0 : 0 ≤ w164545 k / (k : ℝ) ^ 2 := by rw [w795422]; positivity
  have w963490 : (k : ℝ) ≤ (k : ℝ) ^ 4 := by
    calc (k : ℝ) = k * 1 := by ring
      _ ≤ k * (k : ℝ) ^ 3 := by gcongr; exact one_le_pow₀ hk'
      _ = (k : ℝ) ^ 4 := by ring
  have hr1 : w164545 k / (k : ℝ) ^ 2 ≤ 1 := by
    rw [w795422, div_le_one (by positivity)]; linarith
  have w370123 : (k : ℝ) * (w164545 k / (k : ℝ) ^ 2) ≤ 1 / 12 := by
    rw [w795422, mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have w220495 : ∀ i ∈ Finset.Ioc 0 s,
      w591178 k s i ≤ 1 / (4 * w443216 k) * (w164545 k / (k : ℝ) ^ 2 + if i = s then 1 else 0) := by
    intro i hi
    rw [Finset.mem_Ioc] at hi
    unfold w591178
    rw [if_neg (by omega)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    by_cases h : i = s
    · subst h; simp [hr0]
    · rw [if_neg h, add_zero]
      exact pow_le_of_le_one hr0 hr1 (by omega)
  have hsum : ∑ i ∈ Finset.Ioc 0 s, w591178 k s i ≤ 1 / (4 * w443216 k) * (k * (w164545 k / (k : ℝ) ^ 2) + 1) := by
    refine (Finset.sum_le_sum w220495).trans ?_
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Ioc,
        Finset.sum_ite_eq']
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hs' : ((s - 0 : ℕ) : ℝ) ≤ k := by exact_mod_cast (by omega : s - 0 ≤ k)
    rw [nsmul_eq_mul]
    have := mul_le_mul_of_nonneg_right hs' hr0
    split_ifs <;> linarith
  have w125360 : w864701 k s ≤ 1 / 2 := by
    rw [w384700 k s hk]
    apply one_div_le_one_div_of_le (by norm_num)
    exact_mod_cast w199494 k s hk
  have hqs : w443216 k * ∑ i ∈ Finset.Ioc 0 s, w591178 k s i ≤ (k * (w164545 k / (k : ℝ) ^ 2) + 1) / 4 := by
    calc _ ≤ w443216 k * (1 / (4 * w443216 k) * (k * (w164545 k / (k : ℝ) ^ 2) + 1)) :=
          mul_le_mul_of_nonneg_left hsum hq.le
      _ = _ := by field_simp
  unfold w197929
  linarith

theorem w851835 (k s : ℕ) (hk : 1 ≤ k) : 0 < w864701 k s := by
  have hX2 := w199494 k s hk
  have w437185 : (0 : ℝ) < ((960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1) : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 0 < 960 * k ^ 4 * (k ^ 2 + k) * (12 * k ^ 4) ^ (s - 1))
  rw [w384700 k s hk]
  exact one_div_pos.mpr w437185

end w439130.w949381
