module
public import P.M49491

@[expose] public section

namespace w387988

theorem w203133 : ∃ K : ℕ, ∀ n d k y l : ℕ, w572863 n d k y l → 3 ≤ l →
    w122886 n d k * w122886 n d k < k ^ 3 → k < K := by
  refine ⟨64, fun n d k y l h hl hH => ?_⟩
  by_contra hk
  push Not at hk
  obtain ⟨hn, w579870, -, -, hy⟩ := h
  obtain ⟨p, hp, hlt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul (k / 2) (by omega)
  have hpk : p ≤ k := by omega
  have hkp : k < 2 * p := by omega
  set H := w122886 n d k with w736681
  have w350140 : d < p := by
    by_contra hd
    push Not at hd
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    have w701725 : m * p ≤ H := by
      simp only [w736681, w122886, Nat.add_sub_cancel]
      exact (Nat.mul_le_mul_left m hd).trans (Nat.le_add_left _ _)
    have h1 : m * (m + 2) ≤ 2 * (m * p) := by
      rw [← mul_assoc, mul_comm 2 m, mul_assoc]
      exact Nat.mul_le_mul_left m (by omega)
    have h2 : (m * (m + 2)) * (m * (m + 2)) < 4 * (m + 1) ^ 3 := by
      have := Nat.mul_le_mul h1 h1
      have := Nat.mul_le_mul w701725 w701725
      nlinarith
    have hm : 63 ≤ m := by omega
    nlinarith [Nat.mul_le_mul hm hm]
  have hpd : p.Coprime d := Nat.coprime_of_lt_prime w579870.ne' w350140 hp
  have hHp : H < p ^ 2 := by
    have h4 : H * H < p ^ 2 * p ^ 2 := by
      have w963490 : 16 * k ^ 3 ≤ k ^ 4 := by
        rw [pow_succ k 3, mul_comm (k ^ 3) k]
        exact Nat.mul_le_mul_right _ (by omega)
      have : k ^ 4 ≤ (2 * p) ^ 4 := Nat.pow_le_pow_left hkp.le 4
      nlinarith
    exact Nat.mul_self_lt_mul_self_iff.mp h4
  have w725415 := w430530 (d := d) k hn hp hHp
  have hlo := w204119 (d := d) n k hp.pos hpd
  have hhi := w686336 (d := d) n k hp.pos hpd
  have w187259 : k / p = 1 := by
    exact Nat.div_eq_of_lt_le (by omega) (by omega)
  rw [hy, Nat.factorization_pow] at w725415
  simp only [Finsupp.smul_apply, smul_eq_mul] at w725415
  rw [w187259] at hlo hhi
  rcases Nat.eq_zero_or_pos (y.factorization p) with h0 | h0
  · rw [h0, mul_zero] at w725415
    omega
  · have : 3 ≤ l * y.factorization p := le_trans hl (Nat.le_mul_of_pos_right l h0)
    omega

end w387988
