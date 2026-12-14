module
public import P.M34985

@[expose] public section

namespace w439130.w409989

open w351061

namespace w771197

theorem w799737 {m : ℕ} (hm : m ≠ 0) : w856042 m ≤ m :=
  Nat.le_of_dvd (Nat.pos_of_ne_zero hm) (Nat.prod_primeFactors_dvd m)

theorem w769985 {m n : ℕ} (h : m ∣ n) (hn : n ≠ 0) : w856042 m ≤ w856042 n :=
  Finset.prod_le_prod_of_subset_of_one_le (Nat.primeFactors_mono h hn)
    (fun _ hp _ => (Nat.prime_of_mem_primeFactors hp).one_lt.le)

theorem w248976 (m : ℕ) {k : ℕ} (hk : k ≠ 0) : w856042 (m ^ k) = w856042 m := by
  unfold w856042
  rw [Nat.primeFactors_pow m hk]

theorem w725202 {n a b c d : ℕ} (hn : 0 < n) (ha : n = a ^ 2 * b ^ 3)
    (hc : n + 1 = c ^ 2 * d ^ 3) : w856042 (n * 1 * (n + 1)) ≤ a * b * c * d := by
  have w713276 : a * b * c * d ≠ 0 := by
    have h1 : a ^ 2 * b ^ 3 ≠ 0 := by omega
    have h2 : c ^ 2 * d ^ 3 ≠ 0 := by omega
    simp only [mul_ne_zero_iff, pow_ne_zero_iff, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true] at h1 h2 ⊢
    exact ⟨⟨⟨h1.1, h1.2⟩, h2.1⟩, h2.2⟩
  have hdvd : n * 1 * (n + 1) ∣ (a * b * c * d) ^ 3 := by
    rw [mul_one, hc, ha]
    exact ⟨a * c, by ring⟩
  calc w856042 (n * 1 * (n + 1)) ≤ w856042 ((a * b * c * d) ^ 3) :=
        w769985 hdvd (pow_ne_zero 3 w713276)
    _ = w856042 (a * b * c * d) := w248976 _ (by norm_num)
    _ ≤ a * b * c * d := w799737 w713276

end w771197

open w771197 in
theorem w088758 : w771197 := by
  intro ε K hε hK n a b c d hn ha hc
  have habc := hK n 1 (n + 1) hn one_pos (Nat.coprime_one_right n) rfl
  have w062432 := w725202 hn ha hc
  have w740918 : (a * b * c * d) ^ 2 * (b * d) ≤ (n + 1) ^ 2 := by
    have : (a * b * c * d) ^ 2 * (b * d) = n * (n + 1) := by rw [ha] at hc ⊢; rw [hc]; ring
    rw [this, sq]
    exact Nat.mul_le_mul_right _ (Nat.le_succ n)
  set N : ℝ := ((n + 1 : ℕ) : ℝ) with w902749
  set B : ℝ := ((b * d : ℕ) : ℝ) with w332491
  set P : ℝ := ((a * b * c * d : ℕ) : ℝ) with w799076
  set R : ℝ := ((w856042 (n * 1 * (n + 1)) : ℕ) : ℝ) with w726349
  have hN : 0 < N := by positivity
  have hB : 0 ≤ B := by positivity
  have hP : 0 ≤ P := by positivity
  have hR : 0 ≤ R := by positivity
  have w316566 : 0 ≤ 1 + ε := by linarith
  have ht : 0 ≤ (1 + ε) / 2 := by linarith
  have w157207 : N ≤ K * R ^ (1 + ε) := by simpa [w902749, w726349] using habc
  have hK0 : 0 ≤ K := by
    by_contra hneg
    push Not at hneg
    have : K * R ^ (1 + ε) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hneg.le (Real.rpow_nonneg hR _)
    linarith
  have w586463 : R ^ (1 + ε) ≤ P ^ (1 + ε) :=
    Real.rpow_le_rpow hR (by simp only [w726349, w799076]; exact_mod_cast w062432) w316566
  have w728137 : P ^ 2 * B ≤ N ^ 2 := by
    simp only [w799076, w332491, w902749]; exact_mod_cast w740918
  have w462571 : (P ^ 2 * B) ^ ((1 + ε) / 2) ≤ (N ^ 2) ^ ((1 + ε) / 2) :=
    Real.rpow_le_rpow (by positivity) w728137 ht
  have hsq : ∀ x : ℝ, 0 ≤ x → (x ^ 2) ^ ((1 + ε) / 2) = x ^ (1 + ε) := by
    intro x hx
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
    congr 1
    push_cast
    ring
  rw [Real.mul_rpow (by positivity) hB, hsq P hP, hsq N hN.le,
    Real.rpow_add hN, Real.rpow_one] at w462571
  have key : N * B ^ ((1 + ε) / 2) ≤ N * (K * N ^ ε) := by
    calc N * B ^ ((1 + ε) / 2) ≤ K * R ^ (1 + ε) * B ^ ((1 + ε) / 2) :=
          mul_le_mul_of_nonneg_right w157207 (Real.rpow_nonneg hB _)
      _ ≤ K * P ^ (1 + ε) * B ^ ((1 + ε) / 2) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left w586463 hK0)
            (Real.rpow_nonneg hB _)
      _ = K * (P ^ (1 + ε) * B ^ ((1 + ε) / 2)) := by ring
      _ ≤ K * (N * N ^ ε) := mul_le_mul_of_nonneg_left w462571 hK0
      _ = N * (K * N ^ ε) := by ring
  exact le_of_mul_le_mul_left key hN

end w439130.w409989
