module
public import P.M92472
public import P.M66416

@[expose] public section

namespace w439130.w409989.w451509

open w351061 w387988 w439130.w409989

namespace w775613

theorem w923189 {m : ℕ} (hm : m ≠ 0) :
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

theorem w746565 (w491845 : w418395) {m : ℕ} (hm : m ≠ 0) :
    w856042 m ^ 2 * (m / w804813 m) ≤ m ^ 2 := by
  obtain ⟨hQ, w710219⟩ := w923189 hm
  set Q := m / w804813 m
  have he : 0 < w804813 m := Nat.pos_of_ne_zero (left_ne_zero_of_mul (w710219 ▸ hm))
  have w062432 : w856042 m ≤ w804813 m * w856042 Q :=
    calc w856042 m = w856042 (w804813 m * Q) := by rw [w710219]
      _ ≤ w856042 (w804813 m) * w856042 Q := w371999.1 _ _
      _ ≤ w804813 m * w856042 Q := Nat.mul_le_mul_right _ (w371999.2.2.1 _ he)
  calc w856042 m ^ 2 * Q ≤ (w804813 m * w856042 Q) ^ 2 * Q := by gcongr
    _ = w804813 m ^ 2 * (w856042 Q ^ 2 * Q) := by ring
    _ ≤ w804813 m ^ 2 * (Q * Q) := by gcongr; exact w491845 2     Q hQ
    _ = (w804813 m * Q) ^ 2 := by ring
    _ = m ^ 2 := by rw [w710219]

theorem w196930 (k : ℕ) :
    4 * (k : ℝ) * (30 : ℝ) ^ (1 + 1 / 64 : ℝ) ≤ 3600 * k := by
  have h : (30 : ℝ) ^ (1 + 1 / 64 : ℝ) ≤ 30 ^ (2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  have h2 : (30 : ℝ) ^ (2 : ℝ) = 900 := by norm_num
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  nlinarith

end w775613

open w775613 in
theorem w193347 : w775613 := by
  intro w491845 k hK n hn
  set δ : ℝ := 1 / 64 with hδ
  set A : ℝ := 4 * (k : ℝ) * 30 ^ (1 + δ)
  have w671926 : 0 ≤ A := by positivity
  have hA : A ≤ 3600 * k := w196930 k
  set m := Nat.fib n
  have hm0 : 0 < m := Nat.fib_pos.2 (by omega)
  obtain ⟨hQ, -⟩ := w923189 hm0.ne'
  set P := m / w804813 m
  have hR : w856042 m ^ 2 * P ≤ m ^ 2 := w746565 w491845 hm0.ne'
  have hM : (1 : ℝ) ≤ m := by exact_mod_cast hm0
  have hP : (1 : ℝ) ≤ P := by exact_mod_cast hQ.1
  have hR' : ((w856042 m : ℕ) : ℝ) ^ 2 * P ≤ (m : ℝ) ^ 2 := by exact_mod_cast hR
  set r : ℝ := ((w856042 m : ℕ) : ℝ)
  have hr : 0 ≤ r := Nat.cast_nonneg _
  have hb : (m : ℝ) ^ 2 ≤ A * ((m : ℝ) * r) ^ (1 + δ) := by
    have := hK n hn
    rw [mul_assoc 30, Real.mul_rpow (by norm_num) (by positivity)] at this
    simpa only [A, mul_assoc] using this
  have hsq : (m : ℝ) ^ 4 ≤ A ^ 2 * (((m : ℝ) * r) ^ 2) ^ (1 + δ) := by
    rw [← Real.rpow_pow_comm (by positivity), ← mul_pow,
      show (m : ℝ) ^ 4 = ((m : ℝ) ^ 2) ^ 2 by ring]
    exact pow_le_pow_left₀ (by positivity) hb 2
  have w354342 : ((m : ℝ) ^ 4) ^ (1 + δ) = (m : ℝ) ^ (1 / 16 : ℝ) * (m : ℝ) ^ 4 := by
    rw [← Real.rpow_natCast (m : ℝ) 4, ← Real.rpow_mul (by positivity),
      ← Real.rpow_add (by positivity)]
    congr 1
    push_cast
    rw [hδ]
    ring
  have key : (P : ℝ) ^ (1 + δ) * (m : ℝ) ^ 4 ≤ A ^ 2 * (m : ℝ) ^ (1 / 16 : ℝ) * (m : ℝ) ^ 4 :=
    calc (P : ℝ) ^ (1 + δ) * (m : ℝ) ^ 4
        ≤ (P : ℝ) ^ (1 + δ) * (A ^ 2 * (((m : ℝ) * r) ^ 2) ^ (1 + δ)) := by gcongr
      _ = A ^ 2 * (((m : ℝ) * r) ^ 2 * P) ^ (1 + δ) := by
          rw [Real.mul_rpow (by positivity) (by positivity)]
          ring
      _ ≤ A ^ 2 * ((m : ℝ) ^ 4) ^ (1 + δ) := by
          gcongr
          calc ((m : ℝ) * r) ^ 2 * P = (m : ℝ) ^ 2 * (r ^ 2 * P) := by ring
            _ ≤ (m : ℝ) ^ 2 * (m : ℝ) ^ 2 := by gcongr
            _ = (m : ℝ) ^ 4 := by ring
      _ = A ^ 2 * (m : ℝ) ^ (1 / 16 : ℝ) * (m : ℝ) ^ 4 := by rw [w354342]; ring
  have w462405 := le_of_mul_le_mul_right key (by positivity)
  calc ((m / w804813 m : ℕ) : ℝ) = (P : ℝ) := rfl
    _ ≤ (P : ℝ) ^ (1 + δ) := Real.self_le_rpow_of_one_le hP (by norm_num)
    _ ≤ A ^ 2 * (m : ℝ) ^ (1 / 16 : ℝ) := w462405
    _ ≤ (3600 * (k : ℝ)) ^ 2 * (m : ℝ) ^ (1 / 16 : ℝ) := by gcongr
    _ = ((w669668 k : ℕ) : ℝ) * (Nat.fib n : ℝ) ^ (1 / 16 : ℝ) := by
          simp only [w669668, m]
          push_cast
          ring

end w439130.w409989.w451509
