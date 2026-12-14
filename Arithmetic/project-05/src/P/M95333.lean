module
public import P.M81656

@[expose] public section

namespace w439130.w409989

open w351061 w387988

namespace w233178

theorem w849814 (hB : w760194) (hR : w750327) (n k : ℕ) :
    (∏ m ∈ Finset.Ioc n (n + k), w769405 m) * w856042 (∏ m ∈ Finset.Ioc n (n + k), m) ^ 2 ≤
      (∏ m ∈ Finset.Ioc n (n + k), m) ^ 2 := by
  have h1 : (∏ m ∈ Finset.Ioc n (n + k), w769405 m) *
      (∏ m ∈ Finset.Ioc n (n + k), w856042 m) ^ 2 ≤ (∏ m ∈ Finset.Ioc n (n + k), m) ^ 2 := by
    rw [← Finset.prod_pow, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod fun m hm => hB m ?_
    exact lt_of_le_of_lt (Nat.zero_le n) (Finset.mem_Ioc.mp hm).1
  refine le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ 2)) h1
  exact hR _ id

theorem w718787 (n k : ℕ) (hn : 1 ≤ n) :
    ∏ m ∈ Finset.Ioc n (n + k), m ≤ ((1 + k) * n) ^ k := by
  have h := Finset.prod_le_pow_card (Finset.Ioc n (n + k)) (fun m => m) ((1 + k) * n)
    (fun m hm => by
      have := (Finset.mem_Ioc.mp hm).2
      nlinarith)
  simpa [Nat.card_Ioc] using h

theorem w262436 (n : ℝ) (hn : 0 < n) (k : ℕ) (ε : ℝ) :
    (n ^ ((k : ℝ) - 1 - ε / 2)) ^ 2 * n ^ (2 + ε) = n ^ (2 * k) := by
  rw [← Real.rpow_natCast (n ^ _), ← Real.rpow_mul hn.le, ← Real.rpow_add hn,
    ← Real.rpow_natCast]
  congr 1
  push_cast
  ring

end w233178

open w233178 in
theorem w458095 : w233178 := by
  intro hB hR hS k hk ε hε
  obtain ⟨c, hc, w621878⟩ := hS k hk (ε / 2) (by positivity)
  refine ⟨((1 + k : ℝ) ^ (2 * k)) / c ^ 2, fun n hn => ?_⟩
  have w143865 : (0 : ℝ) < n := by exact_mod_cast hn
  set P := ∏ m ∈ Finset.Ioc n (n + k), m
  set x : ℝ := (n : ℝ) ^ ((k : ℝ) - 1 - ε / 2) with hx
  have w062432 := w621878 n hn
  have w221876 : (0 : ℝ) < w856042 P := lt_of_lt_of_le (by positivity) w062432
  have w137697 : ((∏ m ∈ Finset.Ioc n (n + k), w769405 m : ℕ) : ℝ) * (w856042 P : ℝ) ^ 2 ≤
      (P : ℝ) ^ 2 := by exact_mod_cast w849814 hB hR n k
  have w704251 : (P : ℝ) ≤ ((1 + k) * n : ℝ) ^ k := by exact_mod_cast w718787 n k hn
  have hP2 : (P : ℝ) ^ 2 ≤ ((1 + k : ℝ) ^ (2 * k)) / c ^ 2 * (n : ℝ) ^ (2 + ε) * (c * x) ^ 2 := by
    calc (P : ℝ) ^ 2 ≤ (((1 + k) * n : ℝ) ^ k) ^ 2 := pow_le_pow_left₀ (by positivity) w704251 2
      _ = (1 + k : ℝ) ^ (2 * k) * (n : ℝ) ^ (2 * k) := by
        rw [← pow_mul, mul_pow, mul_comm k 2]
      _ = ((1 + k : ℝ) ^ (2 * k)) / c ^ 2 * (n : ℝ) ^ (2 + ε) * (c * x) ^ 2 := by
        rw [← w262436 (n : ℝ) w143865 k ε, ← hx]
        field_simp
  have hcx : (c * x) ^ 2 ≤ (w856042 P : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) w062432 2
  have hfin : ((∏ m ∈ Finset.Ioc n (n + k), w769405 m : ℕ) : ℝ) * (w856042 P : ℝ) ^ 2 ≤
      ((1 + k : ℝ) ^ (2 * k)) / c ^ 2 * (n : ℝ) ^ (2 + ε) * (w856042 P : ℝ) ^ 2 :=
    w137697.trans (hP2.trans (mul_le_mul_of_nonneg_left hcx (by positivity)))
  have := le_of_mul_le_mul_right hfin (pow_pos w221876 2)
  simpa using this

end w439130.w409989
