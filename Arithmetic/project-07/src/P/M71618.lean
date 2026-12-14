module
public import P.M86982
public import Mathlib.NumberTheory.ArithmeticFunction.Misc

public section

noncomputable section
namespace w439130.w979832

private lemma w751568 (m k : ℕ) (hm : 0 < m) :
    (k : ℝ) + 1 ≤ (2 * m + 1 : ℝ) * (2 : ℝ) ^ ((k : ℝ) / m) := by
  have h1 : k + 1 ≤ m * (k / m + 1) := by
    rw [show m * (k / m + 1) = k / m * m + m by ring]
    exact Nat.lt_div_mul_add hm
  have h2 : k / m + 1 ≤ 2 ^ (k / m) := Nat.lt_two_pow_self
  have h3 : k + 1 ≤ (2 * m + 1) * 2 ^ (k / m) :=
    calc k + 1 ≤ m * (k / m + 1) := h1
      _ ≤ m * 2 ^ (k / m) := Nat.mul_le_mul_left _ h2
      _ ≤ (2 * m + 1) * 2 ^ (k / m) := Nat.mul_le_mul_right _ (by omega)
  have h4 : (2 : ℝ) ^ ((k / m : ℕ) : ℝ) ≤ (2 : ℝ) ^ ((k : ℝ) / m) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) Nat.cast_div_le
  rw [Real.rpow_natCast] at h4
  have h5 : ((k + 1 : ℕ) : ℝ) ≤ (((2 * m + 1) * 2 ^ (k / m) : ℕ) : ℝ) := by exact_mod_cast h3
  push_cast at h5
  calc (k : ℝ) + 1 ≤ (2 * m + 1) * 2 ^ (k / m) := h5
    _ ≤ (2 * m + 1 : ℝ) * (2 : ℝ) ^ ((k : ℝ) / m) := by gcongr

private lemma w244084 (m p k : ℕ) (hm : 0 < m) (hp : p.Prime) :
    (k : ℝ) + 1 ≤ (2 * m + 1 : ℝ) * ((p : ℝ) ^ k) ^ (1 / (m : ℝ)) := by
  have h : (2 : ℝ) ^ ((k : ℝ) / m) ≤ ((p : ℝ) ^ k) ^ (1 / (m : ℝ)) := by
    rw [← Real.rpow_natCast (p : ℝ), ← Real.rpow_mul (by positivity), mul_one_div]
    exact Real.rpow_le_rpow (by norm_num) (by exact_mod_cast hp.two_le) (by positivity)
  calc (k : ℝ) + 1 ≤ (2 * m + 1 : ℝ) * (2 : ℝ) ^ ((k : ℝ) / m) := w751568 m k hm
    _ ≤ (2 * m + 1 : ℝ) * ((p : ℝ) ^ k) ^ (1 / (m : ℝ)) := by gcongr

private lemma w600600 (m p k : ℕ) (hm : 0 < m) (hp : 2 ^ m ≤ p) :
    (k : ℝ) + 1 ≤ ((p : ℝ) ^ k) ^ (1 / (m : ℝ)) := by
  have h1 : ((2 : ℝ) ^ m) ^ ((k : ℝ) / m) ≤ ((p : ℝ) ^ k) ^ (1 / (m : ℝ)) := by
    rw [← Real.rpow_natCast (p : ℝ), ← Real.rpow_mul (by positivity), mul_one_div]
    exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast hp) (by positivity)
  have hm' : (m : ℝ) ≠ 0 := by positivity
  have h2 : ((2 : ℝ) ^ m) ^ ((k : ℝ) / m) = 2 ^ k := by
    rw [← Real.rpow_natCast 2 m, ← Real.rpow_mul (by norm_num),
      show (m : ℝ) * ((k : ℝ) / m) = k by field_simp, Real.rpow_natCast]
  have h3 : ((k + 1 : ℕ) : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) := by exact_mod_cast Nat.lt_two_pow_self
  push_cast at h3
  linarith

private lemma w356114 (m : ℕ) (hm : 0 < m) (s : ℕ) (hs : s ≠ 0) :
    (s.divisors.card : ℝ) ≤
      (2 * m + 1 : ℝ) ^ (s.primeFactors.filter (· < 2 ^ m)).card * (s : ℝ) ^ (1 / (m : ℝ)) := by
  induction s using Nat.recOnPosPrimePosCoprime with
  | prime_pow p k hp hk =>
    rw [← ArithmeticFunction.sigma_zero_apply, ArithmeticFunction.sigma_zero_apply_prime_pow hp,
      Nat.primeFactors_prime_pow hk.ne' hp, Finset.filter_singleton]
    push_cast
    by_cases h : p < 2 ^ m
    · simp only [h, ite_true, Finset.card_singleton, pow_one]
      exact w244084 m p k hm hp
    · simp only [h, ite_false, Finset.card_empty, pow_zero, one_mul]
      exact w600600 m p k hm (not_lt.1 h)
  | zero => exact absurd rfl hs
  | one => simp
  | coprime a b ha hb hab iha ihb =>
    rw [Nat.Coprime.card_divisors_mul hab, hab.primeFactors_mul, Finset.filter_union,
      Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hab.disjoint_primeFactors),
      pow_add, Nat.cast_mul, Nat.cast_mul, Real.mul_rpow (by positivity) (by positivity)]
    refine (mul_le_mul (iha (by omega)) (ihb (by omega)) (by positivity) (by positivity)).trans
      (le_of_eq (by ring))

theorem w159009 : w878810 := by
  intro n s hs
  have key := w356114 (2 * n + 2) (by omega) s (by omega)
  have hcard : (s.primeFactors.filter (· < 2 ^ (2 * n + 2))).card ≤ 2 ^ (2 * n + 2) :=
    calc _ ≤ (Finset.range (2 ^ (2 * n + 2))).card := Finset.card_le_card fun p hp => by
          simp only [Finset.mem_filter, Finset.mem_range] at hp ⊢
          exact hp.2
      _ = 2 ^ (2 * n + 2) := Finset.card_range _
  have he : (1 / ((2 * n + 2 : ℕ) : ℝ)) = (1 / (2 * n + 2) : ℝ) := by push_cast; ring
  have hc : (2 * ((2 * n + 2 : ℕ) : ℝ) + 1) = ((4 * n + 5 : ℕ) : ℝ) := by push_cast; ring
  rw [he, hc] at key
  refine key.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  unfold w124985
  rw [← Nat.cast_pow]
  exact_mod_cast Nat.pow_le_pow_right (by omega) hcard

end w439130.w979832
