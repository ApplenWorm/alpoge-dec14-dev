module

public import Mathlib

@[expose] public section

open Finset
namespace w357961.w080701.w816080

def w440245 (n : ℕ) : Finset ℕ := (Ioc n (2 * n)).filter Nat.Prime

theorem w379590 {n : ℕ} (hn : 0 < n) :
    ∏ p ∈ range (2 * n / 3 + 1), p ^ n.centralBinom.factorization p
      ≤ (2 * n) ^ Nat.sqrt (2 * n) * 4 ^ (2 * n / 3) := by
  have w980399 : 1 ≤ 2 * n := mul_pos (zero_lt_two' ℕ) hn
  let S := {p ∈ range (2 * n / 3 + 1) | Nat.Prime p}
  let f x := x ^ n.centralBinom.factorization x
  have hS : ∏ x ∈ S, f x = ∏ x ∈ range (2 * n / 3 + 1), f x := by
    refine prod_filter_of_ne fun p _ h => ?_
    contrapose h
    dsimp only [f]
    rw [Nat.factorization_eq_zero_of_not_prime n.centralBinom h, pow_zero]
  rw [← hS, ← prod_filter_mul_prod_filter_not S (· ≤ Nat.sqrt (2 * n))]
  apply mul_le_mul'
  · refine (prod_le_prod fun p _ => (?_ : f p ≤ 2 * n)).trans ?_
    · exact Nat.pow_factorization_choose_le w980399
    have hcard : (Icc 1 (Nat.sqrt (2 * n))).card = Nat.sqrt (2 * n) := by rw [Nat.card_Icc, Nat.add_sub_cancel]
    rw [prod_const]
    refine pow_right_mono₀ w980399 ((card_le_card fun x hx => ?_).trans hcard.le)
    obtain ⟨h1, h2⟩ := mem_filter.1 hx
    exact mem_Icc.mpr ⟨(mem_filter.1 h1).2.one_lt.le, h2⟩
  · refine le_trans ?_ (primorial_le_four_pow (2 * n / 3))
    refine (prod_le_prod fun p hp => (?_ : f p ≤ p)).trans ?_
    · obtain ⟨h1, h2⟩ := mem_filter.1 hp
      refine (pow_right_mono₀ (mem_filter.1 h1).2.one_lt.le ?_).trans (pow_one p).le
      exact Nat.factorization_choose_le_one (Nat.sqrt_lt'.mp <| not_le.1 h2)
    refine prod_le_prod_of_subset_of_one_le (filter_subset _ _) ?_
    exact fun p hp _ => (mem_filter.1 hp).2.one_lt.le

theorem w061122 {n : ℕ} (hn : 2 < n) :
    n.centralBinom ≤ (2 * n) ^ Nat.sqrt (2 * n) * 4 ^ (2 * n / 3) * (2 * n) ^ (w440245 n).card := by
  have w143865 : 0 < n := by omega
  let f x := x ^ n.centralBinom.factorization x
  have hdisj : Disjoint (range (2 * n / 3 + 1)) (w440245 n) := by
    refine disjoint_left.2 fun p hp hp' => ?_
    have h1 := mem_range.1 hp
    have h2 := (mem_Ioc.1 (mem_filter.1 hp').1).1
    omega
  have hsplit : n.centralBinom = ∏ p ∈ range (2 * n / 3 + 1) ∪ w440245 n, f p := by
    refine (Eq.trans ?_ n.prod_pow_factorization_centralBinom).symm
    apply prod_subset
    · intro p hp
      rcases mem_union.1 hp with h | h
      · have := mem_range.1 h
        exact mem_range.2 (by omega)
      · have := (mem_Ioc.1 (mem_filter.1 h).1).2
        exact mem_range.2 (by omega)
    intro p hp hp'
    rw [mem_union, not_or, mem_range] at hp'
    have hp2 := mem_range.1 hp
    dsimp only [f]
    by_cases hprime : p.Prime
    · have hpn : p ≤ n := by
        by_contra hlt
        exact hp'.2 (mem_filter.2 ⟨mem_Ioc.2 ⟨by omega, by omega⟩, hprime⟩)
      rw [Nat.factorization_centralBinom_of_two_mul_self_lt_three_mul hn hpn (by omega), pow_zero]
    · rw [Nat.factorization_eq_zero_of_not_prime n.centralBinom hprime, pow_zero]
  rw [hsplit, prod_union hdisj]
  refine mul_le_mul' (w379590 w143865) ?_
  refine (prod_le_prod fun p _ => (?_ : f p ≤ 2 * n)).trans (by rw [prod_const])
  exact Nat.pow_factorization_choose_le (by omega)

theorem w028920 {n : ℕ} (hn : 4 ≤ n) :
    (n : ℝ) / 3 ≤ (Nat.sqrt (2 * n) + (w440245 n).card + 1 : ℝ) * Real.log (2 * n) := by
  set k := (w440245 n).card
  set r := Nat.sqrt (2 * n)
  have h1 : 4 ^ (n - 2 * n / 3) * 4 ^ (2 * n / 3) ≤ (2 * n) ^ (r + k + 1) * 4 ^ (2 * n / 3) :=
    calc 4 ^ (n - 2 * n / 3) * 4 ^ (2 * n / 3) = 4 ^ n := by rw [← pow_add]; congr 1; omega
      _ ≤ 2 * n * n.centralBinom := Nat.four_pow_le_two_mul_self_mul_centralBinom n (by omega)
      _ ≤ 2 * n * ((2 * n) ^ r * 4 ^ (2 * n / 3) * (2 * n) ^ k) := by gcongr; exact w061122 (by omega)
      _ = (2 * n) ^ (r + k + 1) * 4 ^ (2 * n / 3) := by ring
  have h2 : 4 ^ (n - 2 * n / 3) ≤ (2 * n) ^ (r + k + 1) := Nat.le_of_mul_le_mul_right h1 (by positivity)
  have h3 : (4 : ℝ) ^ (n - 2 * n / 3) ≤ (2 * n) ^ (r + k + 1) := by exact_mod_cast h2
  have h4 := Real.log_le_log (by positivity) h3
  rw [Real.log_pow, Real.log_pow] at h4
  have w463900 : (1 : ℝ) ≤ Real.log 4 := by
    rw [Real.le_log_iff_exp_le (by norm_num)]
    exact Real.exp_one_lt_d9.le.trans (by norm_num)
  have h5 : (n : ℝ) ≤ 3 * ((n - 2 * n / 3 : ℕ) : ℝ) := by exact_mod_cast (by omega : n ≤ 3 * (n - 2 * n / 3))
  push_cast at h4
  have w911673 : ((n - 2 * n / 3 : ℕ) : ℝ) ≤ ((n - 2 * n / 3 : ℕ) : ℝ) * Real.log 4 :=
    le_mul_of_one_le_right (Nat.cast_nonneg _) w463900
  linarith

theorem w104838 {n : ℕ} {y : ℝ} (hy : 361 ^ 2 ≤ y) (hn : y ^ 10 ≤ 2 * n) :
    y ^ 9 ≤ (w440245 n).card := by
  have hy0 : 0 ≤ y := le_trans (by positivity) hy
  obtain ⟨u, hu0, hu⟩ : ∃ u : ℝ, 0 ≤ u ∧ u ^ 20 = 2 * n :=
    ⟨(2 * n : ℝ) ^ ((20 : ℕ) : ℝ)⁻¹, by positivity, Real.rpow_inv_natCast_pow (by positivity) (by norm_num)⟩
  have w003997 : y ≤ u ^ 2 :=
    le_of_pow_le_pow_left₀ (n := 10) (by norm_num) (by positivity) (by rw [← pow_mul, hu]; exact hn)
  have hu1 : 361 ≤ u := le_of_pow_le_pow_left₀ (n := 2) (by norm_num) hu0 (hy.trans w003997)
  have w313712 : 1 ≤ u := by linarith
  have w520164 : 4 ≤ n := by
    have : (8 : ℝ) ≤ 2 * n := by rw [← hu]; exact le_trans (by linarith) (le_self_pow₀ w313712 (by norm_num))
    exact_mod_cast (by linarith : (4 : ℝ) ≤ n)
  have w977415 : (Nat.sqrt (2 * n) : ℝ) ≤ u ^ 18 := by
    have h1 : (Nat.sqrt (2 * n) : ℝ) ^ 2 ≤ (u ^ 10) ^ 2 := by
      rw [← pow_mul, hu]; exact_mod_cast Nat.sqrt_le' (2 * n)
    exact (le_of_pow_le_pow_left₀ (by norm_num) (by positivity) h1).trans (pow_le_pow_right₀ w313712 (by norm_num))
  have w463900 : Real.log (2 * n) ≤ 20 * u := by
    rw [← hu, Real.log_pow]
    have := Real.log_le_sub_one_of_pos (by linarith : 0 < u)
    push_cast
    linarith
  have w823810 : 0 ≤ Real.log (2 * n) := by rw [← hu]; exact Real.log_nonneg (one_le_pow₀ w313712)
  by_contra hlt
  have hk : ((w440245 n).card : ℝ) ≤ u ^ 18 :=
    (not_le.1 hlt).le.trans ((pow_le_pow_left₀ hy0 w003997 9).trans_eq (by ring))
  have w643135 : 1 ≤ u ^ 18 := one_le_pow₀ w313712
  have w137697 : (n : ℝ) / 3 ≤ 3 * u ^ 18 * (20 * u) :=
    (w028920 w520164).trans (mul_le_mul (by linarith) w463900 w823810 (by positivity))
  have w164070 : 0 < u ^ 19 := by positivity
  have : u ^ 19 * u ≤ u ^ 19 * 360 := by nlinarith
  have := le_of_mul_le_mul_left this w164070
  linarith

end w357961.w080701.w816080
