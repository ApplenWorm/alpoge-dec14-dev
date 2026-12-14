module

public import P.M38247

@[expose] public section

namespace w387988.w007212

open w387988.w304991 Real

private theorem w811832 (A B : ℤ) : 0 < w825106 A B :=
  Finset.prod_pos fun p hp => by
    have hp0 := (Nat.prime_of_mem_primeFactors (Finset.mem_filter.1 hp).1).pos
    split_ifs <;> positivity

theorem w880160 : w086204 := by
  intro w418967 w203990 f n X Y hX hY A B htail
  obtain ⟨d, A', B', hd, -, -, -, -, w660390, -, hcard⟩ := w418967 f X Y hX hY A B htail
  set N := w825106 A' B'
  have hN := w811832 A' B'
  have w290392 : ((d * N : ℕ) : ℝ) ≤ X :=
    calc ((d * N : ℕ) : ℝ) = d * N := by push_cast; rfl
    _ ≤ d ^ 12 * N := by
      gcongr
      exact le_self_pow₀ (by exact_mod_cast hd) (by norm_num)
    _ ≤ X := w660390
  have htwo : (2 : ℝ) ^ (d * N).primeFactors.card ≤ w843416 n * X ^ (1 / ((n : ℝ) + 1)) :=
    (w203990 n (d * N) (Nat.one_le_iff_ne_zero.2 (by positivity))).trans
      (by gcongr)
  calc (3 : ℝ) ^ (w825106 A B).primeFactors.card
      ≤ 3 ^ (d * N).primeFactors.card := pow_le_pow_right₀ (by norm_num) hcard
    _ ≤ ((2 : ℝ) ^ (d * N).primeFactors.card) ^ 2 := by
      rw [← pow_mul, pow_mul']
      gcongr
      norm_num
    _ ≤ (w843416 n * X ^ (1 / ((n : ℝ) + 1))) ^ 2 := by gcongr
    _ = (w843416 n : ℝ) ^ 2 * X ^ (2 / ((n : ℝ) + 1)) := by
      rw [mul_pow, ← rpow_mul_natCast (by linarith)]
      congr 2
      push_cast
      ring

end w387988.w007212
