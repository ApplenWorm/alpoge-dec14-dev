module
public import P.M04881
public import P.M81424
public import P.M30681
public import Mathlib.Computability.Primrec.Basic

@[expose] public section

namespace w387988

open w351061

def w011413 (k : ℕ) : ℕ := max 100 (257 * k + 1)

private theorem w145011 : ∀ k : ℕ, 2 * k ≤ 2 ^ k + 2
  | 0 => by norm_num
  | 1 => by norm_num
  | k + 2 => by
    have ih := w145011 (k + 1)
    have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    have e1 : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
    have e2 : 2 ^ (k + 2) = 4 * 2 ^ k := by ring
    rw [e1] at ih
    rw [e2]
    linarith

private theorem w002579 (b : ℕ) : 2 * Nat.log 2 b ≤ b + 2 := by
  rcases eq_or_ne b 0 with rfl | hb
  · simp
  · have h1 := Nat.pow_log_le_self 2 hb
    have h2 := w145011 (Nat.log 2 b)
    linarith

theorem w690719 : Monotone w011413 := by
  intro a b hab
  exact max_le_max le_rfl (by omega)

theorem w490036 : Primrec w011413 := by
  unfold w011413
  exact Primrec.nat_max.comp (Primrec.const 100)
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 257) Primrec.id) (Primrec.const 1))

theorem w658276 {K : ℕ → ℕ → ℕ → ℕ} (hK : w437712 K) (n m b : ℕ)
    (hn : w011413 (K 100 (Nat.factorial 100) 1) ≤ n) (hm : 100 ≤ m) (hmn : 2 * m < n)
    (w463900 : (m : ℝ) ≤ 10 * Real.logb 2 n) (hp : ∀ p : ℕ, p.Prime → p ∣ n.descFactorial m → p ≤ b)
    (hdvd : b.factorial ∣ n.descFactorial m) : False := by
  set k := K 100 (Nat.factorial 100) 1
  have w536080 : 100 ≤ n := le_trans (le_max_left _ _) hn
  have w999132 : 257 * k + 1 ≤ n := le_trans (le_max_right _ _) hn
  have w630443 : (257 : ℝ) * k + 1 ≤ n := by exact_mod_cast w999132
  have w532320 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hmn' : m ≤ n := by omega
  have hD : n.descFactorial m ≠ 0 := by
    rw [Ne, Nat.descFactorial_eq_zero_iff_lt]
    omega
  have w715732 : n.descFactorial 100 ∣ n.descFactorial m :=
    Dvd.intro_left _ (Nat.descFactorial_mul_descFactorial hm)
  have w062432 : w856042 (n.descFactorial 100) ≤ w856042 (n.descFactorial m) := by
    unfold w856042
    apply Finset.prod_le_prod_of_subset_of_one_le (Nat.primeFactors_mono w715732 hD)
    intro p hp _
    exact (Nat.prime_of_mem_primeFactors hp).one_lt.le
  have h4 := w514200 hp
  have w800715 := w925601 hK (j := 100) (by norm_num) n w536080
  have hA : (n : ℝ) ^ ((100 : ℝ) - 3 / 2) ≤ (k : ℝ) * (4 : ℝ) ^ b := by
    have w306385 : (w856042 (n.descFactorial 100) : ℝ) ≤ (w856042 (n.descFactorial m) : ℝ) := by
      exact_mod_cast w062432
    have w110434 : (w856042 (n.descFactorial m) : ℝ) ≤ ((4 ^ b : ℕ) : ℝ) := by exact_mod_cast h4
    push_cast at w800715 w110434
    calc (n : ℝ) ^ ((100 : ℝ) - 3 / 2) ≤ (k : ℝ) * (w856042 (n.descFactorial 100) : ℝ) := w800715
      _ ≤ (k : ℝ) * (4 : ℝ) ^ b := mul_le_mul_of_nonneg_left (w306385.trans w110434) w532320
  have hv1 : padicValNat 2 b.factorial ≤ padicValNat 2 (n.descFactorial m) := by
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    rw [← padicValNat_dvd_iff_le hD]
    exact pow_padicValNat_dvd.trans hdvd
  have w291978 := w096478 hmn'
  have w677075 := w326297 b
  have hlb := w002579 b
  have hb : b ≤ 2 * m + 2 * Nat.log 2 n + 4 := by omega
  have hln : (Nat.log 2 n : ℝ) ≤ Real.logb 2 n := by
    have := Real.natLog_le_logb n 2
    simpa using this
  have w457901 : (b : ℝ) ≤ Real.logb 2 n * 22 + 4 := by
    have : (b : ℝ) ≤ 2 * m + 2 * (Nat.log 2 n : ℝ) + 4 := by exact_mod_cast hb
    linarith
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have w907341 : (2 : ℝ) ^ (8 : ℝ) = 256 := by
    rw [show (8 : ℝ) = ((8 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num
  have w040426 : (4 : ℝ) ^ b ≤ 256 * (n : ℝ) ^ (44 : ℝ) := by
    calc (4 : ℝ) ^ b = (2 : ℝ) ^ ((2 * b : ℕ) : ℝ) := by
          rw [Real.rpow_natCast, pow_mul]
          norm_num
      _ ≤ (2 : ℝ) ^ (Real.logb 2 n * 44 + 8) := by
          apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
          push_cast
          linarith
      _ = 256 * (n : ℝ) ^ (44 : ℝ) := by
          rw [Real.rpow_add (by norm_num), Real.rpow_mul (by norm_num),
            Real.rpow_logb (by norm_num) (by norm_num) hnpos, w907341]
          ring
  have hsplit : (n : ℝ) ^ ((100 : ℝ) - 3 / 2) = (n : ℝ) ^ (44 : ℝ) * (n : ℝ) ^ ((109 : ℝ) / 2) := by
    rw [← Real.rpow_add hnpos]
    norm_num
  have w619423 : (n : ℝ) ≤ (n : ℝ) ^ ((109 : ℝ) / 2) := by
    conv_lhs => rw [← Real.rpow_one (n : ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ n)) (by norm_num)
  have w580091 : 0 < (n : ℝ) ^ (44 : ℝ) := Real.rpow_pos_of_pos hnpos _
  have hmid : (n : ℝ) ^ (44 : ℝ) * (n : ℝ) ^ ((109 : ℝ) / 2) ≤ (n : ℝ) ^ (44 : ℝ) * (256 * k) := by
    have h1 := hA.trans (mul_le_mul_of_nonneg_left w040426 w532320)
    rw [hsplit] at h1
    linarith
  have w740289 := le_of_mul_le_mul_left hmid w580091
  linarith

end w387988
