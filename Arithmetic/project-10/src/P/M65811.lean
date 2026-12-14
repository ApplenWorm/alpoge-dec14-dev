module
public import P.M56327

@[expose] public section

namespace w387988

open Real

private lemma w262292 {x : ℝ} (hx : 2 ^ 24 ≤ x) :
    log (x + 1) ≤ x / 8 ∧ 2 * √x * log x ≤ x / 8 := by
  have hx0 : 0 < x := lt_of_lt_of_le (by norm_num) hx
  set t := √(√x) with ht
  have hs : √x = t ^ 2 := by rw [ht, sq_sqrt (sqrt_nonneg x)]
  have w501123 : x = t ^ 4 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, ← hs, sq_sqrt hx0.le]
  have w280031 : 64 ≤ t := by
    rw [ht, le_sqrt (by norm_num) (sqrt_nonneg x), le_sqrt (by norm_num) hx0.le]
    norm_num at hx ⊢
    linarith
  have w217079 : 0 < t := by linarith
  have w270896 : log t ≤ t - 1 := log_le_sub_one_of_pos w217079
  have w922451 : log x = 4 * log t := by rw [w501123, log_pow]; norm_num
  have w203211 : log 2 < 1 := by have := Real.log_two_lt_d9; linarith
  constructor
  · have h1 : log (x + 1) ≤ log (2 * x) :=
      log_le_log (by linarith) (by linarith)
    have h2 : log (2 * x) = log 2 + log x := log_mul (by norm_num) hx0.ne'
    have h3 : 1 + 4 * t ≤ t ^ 4 / 8 := by nlinarith [mul_le_mul w280031 w280031 (by norm_num) w217079.le]
    rw [w501123] at h1 h2 ⊢
    rw [w501123] at w922451
    linarith
  · rw [hs, w922451]
    have w342257 : 0 ≤ t ^ 2 := sq_nonneg t
    have h1 : 2 * t ^ 2 * (4 * log t) ≤ 2 * t ^ 2 * (4 * t) := by
      have : 4 * log t ≤ 4 * t := by linarith
      exact mul_le_mul_of_nonneg_left this (by positivity)
    have h2 : 2 * t ^ 2 * (4 * t) ≤ t ^ 4 / 8 := by
      have : 64 * t ^ 3 ≤ t * t ^ 3 := mul_le_mul_of_nonneg_right w280031 (by positivity)
      nlinarith
    rw [w501123]
    linarith

private lemma w867498 (n : ℕ) : (n : ℝ) / 4 - 2 ^ 22 ≤ Chebyshev.theta n := by
  rcases le_or_gt ((2 : ℝ) ^ 24) n with h | h
  · obtain ⟨h1, h2⟩ := w262292 h
    have ht := Chebyshev.theta_ge n
    have w463900 := Real.log_two_gt_d9
    have hn : (0 : ℝ) ≤ n := n.cast_nonneg
    nlinarith
  · have := Chebyshev.theta_nonneg (n : ℝ)
    linarith

theorem w602489 : w711403 := by
  have w203211 : 0 < log 2 := log_pos one_lt_two
  have hC : 4 + (4 * 2 ^ 22 + 1) / log 2 ≤ ((w313439 : ℕ) : ℝ) := by
    have w673184 : (0.69 : ℝ) < log 2 := by have := Real.log_two_gt_d9; linarith
    have hq : (4 * 2 ^ 22 + 1) / log 2 ≤ 2 ^ 26 - 4 := by
      rw [div_le_iff₀ w203211]
      nlinarith
    unfold w313439
    push_cast
    linarith
  intro M hM
  have hex : ∃ p, p.Prime ∧ ¬ p ∣ M := by
    obtain ⟨p, hp, hpp⟩ := Nat.exists_infinite_primes (M + 1)
    exact ⟨p, hpp, fun h => by have := Nat.le_of_dvd (by omega) h; omega⟩
  classical
  obtain ⟨w159769, w104236⟩ := Nat.find_spec hex
  refine ⟨Nat.find hex, w159769, w104236, ?_⟩
  set l := Nat.find hex with hl
  have w667311 := w159769.two_le
  have hdvd : primorial (l - 1) ∣ M := by
    rw [primorial_eq_prod_primesLE]
    refine Finset.prod_primes_dvd M (fun p hp => (Nat.prime_of_mem_primesLE hp).prime)
      (fun p hp => ?_)
    have w618899 : p < l := by have := Nat.le_of_mem_primesLE hp; omega
    have := Nat.find_min hex w618899
    by_contra hn
    exact this ⟨Nat.prime_of_mem_primesLE hp, hn⟩
  have hle : (primorial (l - 1) : ℝ) ≤ M := by
    exact_mod_cast Nat.le_of_dvd (by omega) hdvd
  have w753458 : Chebyshev.theta ((l - 1 : ℕ) : ℝ) ≤ log M := by
    rw [Chebyshev.theta_eq_log_primorial, Nat.floor_natCast]
    exact log_le_log (by exact_mod_cast primorial_pos _) hle
  have hcast : ((l - 1 : ℕ) : ℝ) = (l : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hbound := w867498 (l - 1)
  rw [hcast] at hbound w753458
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have w327388 : log M ≤ log (2 * M) := log_le_log (by linarith) (by linarith)
  have w546739 : log 2 ≤ log (2 * M) := log_le_log (by norm_num) (by linarith)
  have w036682 : (4 * 2 ^ 22 + 1) / log 2 * log 2 ≤ (4 * 2 ^ 22 + 1) / log 2 * log (2 * M) :=
    mul_le_mul_of_nonneg_left w546739 (div_nonneg (by norm_num) w203211.le)
  rw [div_mul_cancel₀ _ w203211.ne'] at w036682
  have w354342 : (4 + (4 * 2 ^ 22 + 1) / log 2) * log (2 * M) =
      4 * log (2 * M) + (4 * 2 ^ 22 + 1) / log 2 * log (2 * M) := by ring
  have hfin : (4 + (4 * 2 ^ 22 + 1) / log 2) * log (2 * M) ≤
      ((w313439 : ℕ) : ℝ) * log (2 * M) :=
    mul_le_mul_of_nonneg_right hC (by linarith)
  linarith

end w387988
