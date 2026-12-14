module
public import P.M61266

@[expose] public section

namespace w387988

open w351061

private lemma w012972 {y q : ℕ} (hq : q ≠ 0) : w856042 (y ^ q) = w856042 y := by
  unfold w856042
  rw [Nat.primeFactors_pow y hq]

private lemma w704267 {y : ℕ} (hy : y ≠ 0) : w856042 y ≤ y :=
  Nat.le_of_dvd (Nat.pos_of_ne_zero hy) (Nat.prod_primeFactors_dvd y)

private lemma w223848 (y : ℕ) : 1 ≤ w856042 y :=
  Finset.prod_pos fun _ hp => (Nat.prime_of_mem_primeFactors hp).pos

private lemma w787053 {y q K D : ℕ} (hy : 2 ≤ y) (h : y ^ q ≤ D * y ^ K) :
    q < K + Nat.log 2 D + 1 := by
  have hD : D < 2 ^ (Nat.log 2 D + 1) := Nat.lt_pow_succ_log_self (by norm_num) D
  have w869344 : 2 ^ (Nat.log 2 D + 1) ≤ y ^ (Nat.log 2 D + 1) := Nat.pow_le_pow_left hy _
  have w275887 : 0 < y ^ K := pow_pos (by omega) K
  have hlt : y ^ q < y ^ (K + Nat.log 2 D + 1) := by
    calc y ^ q ≤ D * y ^ K := h
      _ < y ^ (Nat.log 2 D + 1) * y ^ K :=
          Nat.mul_lt_mul_of_pos_right (hD.trans_le w869344) w275887
      _ = y ^ (K + Nat.log 2 D + 1) := by rw [← pow_add]; ring_nf
  exact (Nat.pow_lt_pow_iff_right (by omega)).mp hlt

theorem w192862 : w487405 := by
  intro κ C hR g hg k N y q hcop w430034 hy hN
  rcases Nat.eq_zero_or_pos q with hq | hq
  · omega
  have hy0 : y ≠ 0 := by omega
  have w595136 : 0 < N := by rw [hN]; exact pow_pos (by omega) q
  have hb := hR g hg k N w595136 hcop w430034
  rw [hN, w012972 hq.ne'] at hb
  have w369194 : y ^ q ≤ C g k * w856042 y ^ κ g k := by exact_mod_cast hb
  have hle : C g k * w856042 y ^ κ g k ≤ max (C g k) 1 * y ^ max (κ g k) 1 :=
    Nat.mul_le_mul (le_max_left _ _)
      ((Nat.pow_le_pow_right (w223848 y) (le_max_left _ _)).trans
        (Nat.pow_le_pow_left (w704267 hy0) _))
  exact (w787053 hy (w369194.trans hle)).le

end w387988
