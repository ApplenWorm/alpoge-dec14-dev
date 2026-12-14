module

public import P.M29757

public section

namespace w387988

open w351061

private theorem w923189 {m : ℕ} (hm : m ≠ 0) :
    w223414 2 (m / w804813 m) ∧ w804813 m * (m / w804813 m) = m := by
  classical
  set Q := ∏ p ∈ m.primeFactors with ¬ m.factorization p = 1, p ^ m.factorization p
  have w710219 : w804813 m * Q = m := by
    calc w804813 m * Q
        = (∏ p ∈ m.primeFactors with m.factorization p = 1, p ^ m.factorization p) * Q := by
          congr 1
          exact Finset.prod_congr rfl fun p hp ↦ by rw [(Finset.mem_filter.1 hp).2, pow_one]
      _ = ∏ p ∈ m.primeFactors, p ^ m.factorization p :=
          Finset.prod_filter_mul_prod_filter_not _ _ _
      _ = m := (Nat.prod_primeFactors_pow_factorization hm).symm
  have he : 0 < w804813 m := Nat.pos_of_ne_zero (left_ne_zero_of_mul (w710219 ▸ hm))
  have w157548 : m / w804813 m = Q := Nat.div_eq_of_eq_mul_right he w710219.symm
  rw [w157548]
  refine ⟨⟨Finset.prod_pos fun p hp ↦
    pow_pos (Nat.pos_of_mem_primeFactors (Finset.mem_filter.1 hp).1) _, fun l hl w497336 ↦ ?_⟩, w710219⟩
  obtain ⟨p, hp, w159769⟩ := (Nat.prime_iff.1 hl).dvd_finsetProd_iff _ |>.1 w497336
  have hp' := Finset.mem_filter.1 hp
  have hpp := Nat.prime_of_mem_primeFactors hp'.1
  obtain rfl := (Nat.prime_dvd_prime_iff_eq hl hpp).1 (hl.dvd_of_dvd_pow w159769)
  have hpos := hpp.factorization_pos_of_dvd hm (Nat.dvd_of_mem_primeFactors hp'.1)
  exact (pow_dvd_pow l (by omega)).trans (Finset.dvd_prod_of_mem _ hp)

private theorem w746565 (w947525 : w443720) (w491845 : w418395)
    {m : ℕ} (hm : m ≠ 0) : w856042 m ^ 2 * (m / w804813 m) ≤ m ^ 2 := by
  obtain ⟨hQ, w710219⟩ := w923189 hm
  set Q := m / w804813 m
  have he : 0 < w804813 m := Nat.pos_of_ne_zero (left_ne_zero_of_mul (w710219 ▸ hm))
  have w062432 : w856042 m ≤ w804813 m * w856042 Q :=
    calc w856042 m = w856042 (w804813 m * Q) := by rw [w710219]
      _ ≤ w856042 (w804813 m) * w856042 Q := w947525.1 _ _
      _ ≤ w804813 m * w856042 Q := Nat.mul_le_mul_right _ (w947525.2.2.1 _ he)
  calc w856042 m ^ 2 * Q ≤ (w804813 m * w856042 Q) ^ 2 * Q := by gcongr
    _ = w804813 m ^ 2 * (w856042 Q ^ 2 * Q) := by ring
    _ ≤ w804813 m ^ 2 * (Q * Q) := by gcongr; exact w491845 2     Q hQ
    _ = (w804813 m * Q) ^ 2 := by ring
    _ = m ^ 2 := by rw [w710219]

theorem w123756 : w835277 := by
  intro w947525 w491845 ε K hε hK habc a n ha hn
  set m := a ^ n - 1
  have w462571 : 2 ≤ a ^ n := ha.trans (Nat.le_self_pow (by omega) a)
  have hm0 : 0 < m := by omega
  obtain ⟨hQ, -⟩ := w923189 hm0.ne'
  set P := m / w804813 m
  have hR : w856042 (m * a ^ n) ^ 2 * P ≤ a ^ (2 * n + 2) := by
    have hra : w856042 (m * a ^ n) ≤ w856042 m * a := (w947525.1 _ _).trans <|
      Nat.mul_le_mul_left _ ((w947525.2.1 a n (by omega)).le.trans (w947525.2.2.1 a (by omega)))
    calc w856042 (m * a ^ n) ^ 2 * P ≤ (w856042 m * a) ^ 2 * P := by gcongr
      _ = w856042 m ^ 2 * P * a ^ 2 := by ring
      _ ≤ m ^ 2 * a ^ 2 := by gcongr; exact w746565                   w947525 w491845 hm0.ne'
      _ ≤ (a ^ n) ^ 2 * a ^ 2 := by gcongr; omega
      _ = a ^ (2 * n + 2) := by ring
  have w157207 := habc 1 m (a ^ n) one_pos hm0 (Nat.coprime_one_left m) (by omega)
  rw [one_mul] at w157207
  push_cast at w157207
  have hA : (2 : ℝ) ≤ a := by exact_mod_cast ha
  have w671926 : (0 : ℝ) < a := by linarith
  have hP : (1 : ℝ) ≤ P := by exact_mod_cast hQ.1
  have hR' : ((w856042 (m * a ^ n) : ℕ) : ℝ) ^ 2 * P ≤ (a : ℝ) ^ (2 * n + 2) := by exact_mod_cast hR
  rcases le_or_gt ε 1 with w316566 | w316566
  · have hsq : (a : ℝ) ^ (2 * n) ≤ K ^ 2 * (((w856042 (m * a ^ n) : ℕ) : ℝ) ^ 2) ^ (1 + ε) := by
      rw [← Real.rpow_pow_comm (Nat.cast_nonneg _), pow_mul', ← mul_pow]
      exact pow_le_pow_left₀ (by positivity) w157207 2
    have w354342 : ((a : ℝ) ^ (2 * n + 2)) ^ (1 + ε) =
        (a : ℝ) ^ (2 * (1 + ε)) * (a : ℝ) ^ (2 * ε * n) * (a : ℝ) ^ (2 * n) := by
      rw [← Real.rpow_natCast (a : ℝ) (2 * n + 2), ← Real.rpow_natCast (a : ℝ) (2 * n),
        ← Real.rpow_mul w671926.le, ← Real.rpow_add w671926, ← Real.rpow_add w671926]
      congr 1
      push_cast
      ring
    have key : (P : ℝ) ^ (1 + ε) * (a : ℝ) ^ (2 * n) ≤
        K ^ 2 * (a : ℝ) ^ (2 * (1 + ε)) * (a : ℝ) ^ (2 * ε * n) * (a : ℝ) ^ (2 * n) :=
      calc (P : ℝ) ^ (1 + ε) * (a : ℝ) ^ (2 * n)
          ≤ (P : ℝ) ^ (1 + ε) * (K ^ 2 * (((w856042 (m * a ^ n) : ℕ) : ℝ) ^ 2) ^ (1 + ε)) := by
            gcongr
        _ = K ^ 2 * (((w856042 (m * a ^ n) : ℕ) : ℝ) ^ 2 * P) ^ (1 + ε) := by
            rw [Real.mul_rpow (by positivity) (by positivity)]
            ring
        _ ≤ K ^ 2 * ((a : ℝ) ^ (2 * n + 2)) ^ (1 + ε) := by gcongr
        _ = _ := by rw [w354342]; ring
    have w462405 := le_of_mul_le_mul_right key (by positivity)
    have h4 : (a : ℝ) ^ (2 * (1 + ε)) ≤ (a : ℝ) ^ 4 := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by push_cast; linarith)
    calc (P : ℝ) ≤ (P : ℝ) ^ (1 + ε) := Real.self_le_rpow_of_one_le hP (by linarith)
      _ ≤ K ^ 2 * (a : ℝ) ^ (2 * (1 + ε)) * (a : ℝ) ^ (2 * ε * n) := w462405
      _ ≤ K ^ 2 * (a : ℝ) ^ 4 * (a : ℝ) ^ (2 * ε * n) := by gcongr
      _ = (K * (a : ℝ) ^ 2) ^ 2 * (a : ℝ) ^ (2 * ε * n) := by ring
  · have hn' : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    calc (P : ℝ) ≤ (a : ℝ) ^ n := by exact_mod_cast (Nat.div_le_self _ _).trans (by omega)
      _ = (a : ℝ) ^ (n : ℝ) := (Real.rpow_natCast _ _).symm
      _ ≤ (a : ℝ) ^ (2 * ε * n) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by nlinarith)
      _ ≤ (K * (a : ℝ) ^ 2) ^ 2 * (a : ℝ) ^ (2 * ε * n) := by
          refine le_mul_of_one_le_left (by positivity) (one_le_pow₀ ?_)
          exact one_le_mul_of_one_le_of_one_le hK (by nlinarith)

end w387988
