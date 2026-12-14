module
public import P.M29757

public section

namespace w387988

private lemma w007670 (w886878 : w757707) {a N X : ℕ}
    (ha : 2 ≤ a) (hX : a ^ N ≤ X) :
    {n : ℕ | 1 ≤ n ∧ n ≤ N ∧ ∃ p : ℕ, p.Prime ∧ p ∣ a ^ n - 1 ∧ ¬ p ^ 2 ∣ a ^ n - 1 ∧
      orderOf (a : ZMod p) = n}.ncard ≤
      ((Finset.range (X + 1)).filter
        (fun p => p.Prime ∧ ¬ p ∣ a ∧ a ^ (p - 1) % p ^ 2 ≠ 1)).card := by
  rw [← Set.ncard_coe_finset]
  refine Set.ncard_le_ncard_of_injOn (fun n => Classical.epsilon fun p : ℕ => p.Prime ∧
    p ∣ a ^ n - 1 ∧ ¬ p ^ 2 ∣ a ^ n - 1 ∧ orderOf (a : ZMod p) = n) ?_ ?_
  · rintro n ⟨hn, hnN, hex⟩
    obtain ⟨hp, hdvd, hsq, -⟩ := Classical.epsilon_spec hex
    have hpos : 0 < a ^ n - 1 := Nat.sub_pos_of_lt (Nat.one_lt_pow (by omega) (by omega))
    have hle := (Nat.le_of_dvd hpos hdvd).trans
      ((Nat.sub_le _ _).trans ((Nat.pow_le_pow_right (by omega) hnN).trans hX))
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq]
    exact ⟨by omega, hp, w886878 a n _ ha hp hdvd hsq⟩
  · rintro m ⟨-, -, hm⟩ n ⟨-, -, hn⟩ h
    have hm' := (Classical.epsilon_spec hm).2.2.2
    have hn' := (Classical.epsilon_spec hn).2.2.2
    simp only at h
    rw [h] at hm'
    exact hm'.symm.trans hn'

theorem w791387 : w485863 := by
  intro w886878 w725415 a ha
  obtain ⟨c, hc, N₀, hN₀⟩ := w725415 a ha
  have w064753 : 0 < Real.log a := Real.log_pos (by exact_mod_cast ha)
  refine ⟨c / (2 * Real.log a), by positivity, a ^ (N₀ + 1), fun X hX => ?_⟩
  have hN : N₀ + 1 ≤ Nat.log a X := Nat.le_log_of_pow_le (by omega) hX
  have w966046 : X ≠ 0 := (Nat.pos_of_ne_zero (by positivity)).trans_le hX |>.ne'
  have w463900 : Real.log X < (Nat.log a X + 1) * Real.log a := by
    rw [← Nat.cast_succ, ← Real.log_pow]
    exact Real.log_lt_log (by positivity) (by exact_mod_cast Nat.lt_pow_succ_log_self (by omega) X)
  have hcard := w007670 w886878 ha (Nat.pow_log_le_self a w966046)
  have w313712 : (1 : ℝ) ≤ Nat.log a X := by exact_mod_cast (by omega : 1 ≤ Nat.log a X)
  calc c / (2 * Real.log a) * Real.log X
      ≤ c / (2 * Real.log a) * ((Nat.log a X + 1) * Real.log a) := by gcongr
    _ ≤ c * Nat.log a X := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left w313712 (mul_pos hc w064753).le]
    _ ≤ _ := (hN₀ _ (by omega)).trans (by exact_mod_cast hcard)

end w387988
