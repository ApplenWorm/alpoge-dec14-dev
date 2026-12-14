module
public import P.M71087

@[expose] public section

namespace w387988.v622112

open w351061 Real

theorem w048263 {N d : ℕ} (hN : N ≠ 0)
    (h : ∀ l : ℕ, l.Prime → padicValNat l N ≤ d * (1 + padicValNat l d.factorial)) :
    log N ≤ d * log (w856042 N) + (d : ℝ) ^ 2 * log d := by
  have w062432 : w856042 N ≠ 0 := by
    unfold w856042
    exact Finset.prod_ne_zero_iff.mpr fun p hp => (Nat.prime_of_mem_primeFactors hp).ne_zero
  have hfac : d.factorial ≠ 0 := d.factorial_ne_zero
  have hM : w856042 N ^ d * d.factorial ^ d ≠ 0 := mul_ne_zero (pow_ne_zero _ w062432) (pow_ne_zero _ hfac)
  have hdvd : N ∣ w856042 N ^ d * d.factorial ^ d := by
    rw [← Nat.factorization_prime_le_iff_dvd hN hM]
    intro l hl
    by_cases w160814 : l ∣ N
    · have w441806 : l ∣ w856042 N :=
        Finset.dvd_prod_of_mem _ (Nat.mem_primeFactors.mpr ⟨hl, w160814, hN⟩)
      have h1 : 1 ≤ (w856042 N).factorization l :=
        (hl.dvd_iff_one_le_factorization w062432).mp w441806
      rw [Nat.factorization_mul (pow_ne_zero _ w062432) (pow_ne_zero _ hfac), Nat.factorization_pow,
        Nat.factorization_pow, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.smul_apply,
        smul_eq_mul, smul_eq_mul, Nat.factorization_def N hl, Nat.factorization_def d.factorial hl]
      calc padicValNat l N ≤ d * (1 + padicValNat l d.factorial) := h l hl
        _ ≤ d * (w856042 N).factorization l + d * padicValNat l d.factorial := by nlinarith
    · rw [Nat.factorization_eq_zero_of_not_dvd w160814]
      exact Nat.zero_le _
  have hle : N ≤ w856042 N ^ d * d.factorial ^ d := Nat.le_of_dvd (Nat.pos_of_ne_zero hM) hdvd
  have w128625 : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero hN
  have w219289 : (0 : ℝ) < w856042 N := by exact_mod_cast Nat.pos_of_ne_zero w062432
  have w617967 : (0 : ℝ) < d.factorial := by exact_mod_cast Nat.factorial_pos d
  have w527449 : log (d.factorial : ℝ) ≤ d * log d := by
    rw [← Real.log_pow]
    apply Real.log_le_log w617967
    exact_mod_cast Nat.factorial_le_pow d
  calc log N ≤ log ((w856042 N : ℝ) ^ d * (d.factorial : ℝ) ^ d) := by
        apply Real.log_le_log w128625
        exact_mod_cast hle
    _ = d * log (w856042 N) + d * log d.factorial := by
        rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    _ ≤ d * log (w856042 N) + d * (d * log d) := by gcongr
    _ = d * log (w856042 N) + (d : ℝ) ^ 2 * log d := by ring

end w387988.v622112
