module
public import P.M18976
public import P.M95333

@[expose] public section

namespace w439130.w409989.w451509

open w351061 w387988 w439130.w409989 w439130.w409989.w233178

namespace w569118

theorem w268921 (k j : ℕ) :
    (k : ℝ) - 1 - 1 / (((2 * j + 1 : ℕ) : ℝ) + 1) = (k : ℝ) - 1 - 1 / ((j : ℝ) + 1) / 2 := by
  have hj : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  push_cast
  field_simp
  ring

theorem w688113 (m : ℕ) : 0 < w856042 m :=
  Finset.prod_pos fun _ hp => (Nat.prime_of_mem_primeFactors hp).pos

end w569118

open w569118 in
theorem w792692 : w569118 := by
  intro hB hR c hc k hk j n hn
  set ε : ℝ := 1 / ((j : ℝ) + 1)
  have w143865 : (0 : ℝ) < n := by exact_mod_cast hn
  set P := ∏ m ∈ Finset.Ioc n (n + k), m
  set x : ℝ := (n : ℝ) ^ ((k : ℝ) - 1 - ε / 2) with hx
  set C : ℝ := (c k (2 * j + 1) : ℝ) with hC
  have w062432 : x ≤ C * (w856042 P : ℝ) := by
    have := hc k hk (2 * j + 1) n hn
    rwa [w268921] at this
  have w221876 : (0 : ℝ) < w856042 P := by exact_mod_cast w688113 P
  have w137697 : ((∏ m ∈ Finset.Ioc n (n + k), w769405 m : ℕ) : ℝ) * (w856042 P : ℝ) ^ 2 ≤
      (P : ℝ) ^ 2 := by exact_mod_cast w849814 hB hR n k
  have w704251 : (P : ℝ) ≤ ((1 + k) * n : ℝ) ^ k := by exact_mod_cast w718787 n k hn
  have hx0 : 0 ≤ x := by positivity
  have hP2 : (P : ℝ) ^ 2 ≤ (1 + k : ℝ) ^ (2 * k) * (n : ℝ) ^ (2 + ε) * x ^ 2 := by
    calc (P : ℝ) ^ 2 ≤ (((1 + k) * n : ℝ) ^ k) ^ 2 := pow_le_pow_left₀ (by positivity) w704251 2
      _ = (1 + k : ℝ) ^ (2 * k) * (n : ℝ) ^ (2 * k) := by
        rw [← pow_mul, mul_pow, mul_comm k 2]
      _ = (1 + k : ℝ) ^ (2 * k) * (n : ℝ) ^ (2 + ε) * x ^ 2 := by
        rw [← w262436 (n : ℝ) w143865 k ε, ← hx]
        ring
  have hcx : x ^ 2 ≤ (C * (w856042 P : ℝ)) ^ 2 := pow_le_pow_left₀ hx0 w062432 2
  have hfin : ((∏ m ∈ Finset.Ioc n (n + k), w769405 m : ℕ) : ℝ) * (w856042 P : ℝ) ^ 2 ≤
      ((w756011 c k j : ℕ) : ℝ) * (n : ℝ) ^ (2 + ε) * (w856042 P : ℝ) ^ 2 := by
    refine w137697.trans (hP2.trans ?_)
    have : ((w756011 c k j : ℕ) : ℝ) = C ^ 2 * (k + 1 : ℝ) ^ (2 * k) := by
      simp [w756011, hC]
    rw [this]
    calc (1 + k : ℝ) ^ (2 * k) * (n : ℝ) ^ (2 + ε) * x ^ 2
        ≤ (1 + k : ℝ) ^ (2 * k) * (n : ℝ) ^ (2 + ε) * (C * (w856042 P : ℝ)) ^ 2 :=
          mul_le_mul_of_nonneg_left hcx (by positivity)
      _ = C ^ 2 * (k + 1 : ℝ) ^ (2 * k) * (n : ℝ) ^ (2 + ε) * (w856042 P : ℝ) ^ 2 := by ring
  have := le_of_mul_le_mul_right hfin (pow_pos w221876 2)
  simpa using this

end w439130.w409989.w451509
