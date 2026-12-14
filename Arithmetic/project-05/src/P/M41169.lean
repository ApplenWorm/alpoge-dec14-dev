module
public import P.M29757

public section

namespace w387988

open w351061 Filter

private lemma w246051 (w491845 : w418395) {K : ℝ}
    (hK : w376569 (1 / 4) K) {b : ℤ} (hb : b ≠ 0) {n : ℕ}
    (hn : w958142 ((n.factorial : ℤ) + b).natAbs) (w872332 : b.natAbs ≤ n.factorial) :
    (n.factorial : ℝ) ^ 3 ≤ 32 * (K * |(b : ℝ)|) ^ 8 * |(b : ℝ)| ^ 10 * (4 ^ 10 : ℝ) ^ n := by
  set m := ((n.factorial : ℤ) + b).natAbs with hm
  have w713276 : (n.factorial : ℤ) + b ≠ 0 := fun h =>
    hn.1.ne' (by rw [hm, h]; rfl)
  have w062432 : w856042 m ^ 2 ≤ m := w491845 2 m hn
  have w542088 : m ≤ n.factorial + b.natAbs := by simpa using Int.natAbs_add_le (n.factorial : ℤ) b
  have hB : (b.natAbs : ℝ) = |(b : ℝ)| := by push_cast [Nat.cast_natAbs]; rfl
  have w842139 : |(b : ℝ)| ≤ n.factorial := by rw [← hB]; exact_mod_cast w872332
  have hr : (w856042 m : ℝ) ^ 2 ≤ 2 * n.factorial := by
    have : (m : ℝ) ≤ n.factorial + |(b : ℝ)| := by rw [← hB]; exact_mod_cast w542088
    have h2 : ((w856042 m : ℕ) : ℝ) ^ 2 ≤ m := by exact_mod_cast w062432
    linarith
  set F : ℝ := (n.factorial : ℝ)
  set B : ℝ := |(b : ℝ)|
  set r : ℝ := (w856042 m : ℝ)
  have hF : 0 < F := by positivity
  have hX : 0 ≤ 4 ^ n * B * r := by positivity
  have w376869 : F ^ 8 ≤ (K * B) ^ 8 * (4 ^ n * B * r) ^ 10 := by
    calc F ^ 8 ≤ (K * B * (4 ^ n * B * r) ^ (1 + 1 / 4 : ℝ)) ^ 8 :=
          pow_le_pow_left₀ hF.le (hK b n hb w713276) 8
      _ = (K * B) ^ 8 * (4 ^ n * B * r) ^ 10 := by
          rw [mul_pow, ← Real.rpow_natCast (_ ^ (1 + 1 / 4 : ℝ)) 8, ← Real.rpow_mul hX]
          norm_num
  have h5 : (r ^ 2) ^ 5 ≤ (2 * F) ^ 5 := pow_le_pow_left₀ (by positivity) hr 5
  have key : F ^ 5 * F ^ 3 ≤ F ^ 5 * (32 * (K * B) ^ 8 * B ^ 10 * (4 ^ 10) ^ n) := by
    calc F ^ 5 * F ^ 3 = F ^ 8 := by ring
      _ ≤ (K * B) ^ 8 * (4 ^ n * B * r) ^ 10 := w376869
      _ = (K * B) ^ 8 * B ^ 10 * (4 ^ 10) ^ n * (r ^ 2) ^ 5 := by
          rw [← pow_mul, mul_comm 10 n, pow_mul]; ring
      _ ≤ (K * B) ^ 8 * B ^ 10 * (4 ^ 10) ^ n * (2 * F) ^ 5 := by gcongr
      _ = F ^ 5 * (32 * (K * B) ^ 8 * B ^ 10 * (4 ^ 10) ^ n) := by ring
  exact le_of_mul_le_mul_left key (by positivity)

theorem w428010 : w227385 := by
  rintro w491845 ⟨K, hK⟩ b hb
  set C : ℝ := 32 * (K * |(b : ℝ)|) ^ 8 * |(b : ℝ)| ^ 10
  have hC : 0 < C + 1 := by positivity
  obtain ⟨N, hN⟩ := eventually_atTop.1 <|
    (FloorSemiring.tendsto_pow_div_factorial_atTop (4 ^ 10 : ℝ)).eventually_lt_const
      (one_div_pos.2 hC)
  refine (Set.finite_lt_nat (max N b.natAbs)).subset fun n hn => ?_
  by_contra hlt
  have w815254 : N ≤ n := le_of_max_le_left (not_lt.1 hlt)
  have w872332 : b.natAbs ≤ n.factorial := (le_of_max_le_right (not_lt.1 hlt)).trans n.self_le_factorial
  have w570746 := w246051 w491845 hK hb hn w872332
  have hlt' := hN n w815254
  have hF : (0 : ℝ) < n.factorial := by positivity
  have w203289 : (1 : ℝ) ≤ n.factorial := by exact_mod_cast n.factorial_pos
  rw [div_lt_div_iff₀ hF hC, one_mul] at hlt'
  have : (n.factorial : ℝ) ≤ (n.factorial : ℝ) ^ 3 := le_self_pow₀ w203289 (by norm_num)
  nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 4 ^ 10) n]

end w387988

end
