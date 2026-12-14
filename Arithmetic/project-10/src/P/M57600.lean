module

public import P.M38247

@[expose] public section

namespace w387988.w007212

open w387988.w304991

private theorem w839310 (d : ℤ) (A B : ℤ) :
    w160820 (d ^ 4 * A) (d ^ 6 * B) = d ^ 12 * w160820 A B := by
  unfold w160820; ring

private theorem w319669 {p : ℕ} {A B : ℤ} (h : w059455 p A B ≠ 0) :
    5 ≤ p ∧ (p : ℤ) ∣ w160820 A B := by
  unfold w059455 at h
  split_ifs at h with h₁ h₂ <;> first | exact absurd rfl h | exact ⟨not_lt.mp h₁, h₂⟩

private theorem w429899 {p : ℕ} {A B : ℤ} (hp : 5 ≤ p)
    (hd : (p : ℤ) ∣ w160820 A B) : w059455 p A B ≠ 0 := by
  unfold w059455
  split_ifs <;> omega

private theorem w267459 (hI : w816764) {d : ℕ} {A' B' : ℤ}
    (hd : 1 ≤ d) (hD : w160820 A' B' ≠ 0) :
    (w825106 ((d : ℤ) ^ 4 * A') ((d : ℤ) ^ 6 * B')).primeFactors.card ≤
      (d * w825106 A' B').primeFactors.card := by
  have w341762 : w160820 ((d : ℤ) ^ 4 * A') ((d : ℤ) ^ 6 * B') ≠ 0 := by
    rw [w839310]; exact mul_ne_zero (pow_ne_zero _ (by exact_mod_cast (by omega))) hD
  have hN : w825106 A' B' ≠ 0 := by
    intro h
    have := (hI A' B' hD).1
    rw [h, zero_mul] at this
    exact hD (Int.natAbs_eq_zero.mp this.symm)
  apply Finset.card_le_card
  intro p hp
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hfac : w059455 p ((d : ℤ) ^ 4 * A') ((d : ℤ) ^ 6 * B') ≠ 0 := by
    rw [← ((hI _ _ w341762).2 p hpp).2.2.1]
    exact Finsupp.mem_support_iff.mp (by rwa [Nat.support_factorization])
  obtain ⟨h5, hdvd⟩ := w319669 hfac
  rw [w839310] at hdvd
  refine Nat.mem_primeFactors.mpr ⟨hpp, ?_, mul_ne_zero (by omega) hN⟩
  rcases (Nat.prime_iff_prime_int.mp hpp).dvd_or_dvd hdvd with h | h
  · exact dvd_mul_of_dvd_left
      (Int.natCast_dvd_natCast.mp ((Nat.prime_iff_prime_int.mp hpp).dvd_of_dvd_pow h)) _
  · refine dvd_mul_of_dvd_right (Nat.dvd_of_factorization_pos ?_) _
    rw [((hI A' B' hD).2 p hpp).2.2.1]
    exact w429899 h5 h

theorem w760653 : w553070 := by
  intro hS hT hI f X Y hX hY A B ⟨hD, n, w515559, w997474, hle⟩
  obtain ⟨d, A', B', hd, rfl, rfl, w418967⟩ := hS A B hD
  have hD' : w160820 A' B' ≠ 0 := by
    rw [w839310] at hD; exact right_ne_zero_of_mul hD
  have hn : 1 ≤ n := by exact_mod_cast (hY.trans_lt w515559).le
  obtain ⟨hdvd, w269974⟩ := hT f d A' B' hd w418967 hD' n hn w997474
  obtain ⟨w333736, -⟩ := hI A' B' hD'
  set N := w825106 A' B'
  set J := w397755 A' B'
  have w513829 : 0 < J := Nat.pos_of_ne_zero fun h => hD' <| Int.natAbs_eq_zero.mp <| by
    rw [← w333736, h, mul_zero]
  have habs : ((|w160820 ((d : ℤ) ^ 4 * A') ((d : ℤ) ^ 6 * B')| : ℤ) : ℝ) =
      (d : ℝ) ^ 12 * N * J := by
    rw [w839310, abs_mul, abs_pow, Nat.abs_cast, ← Int.natCast_natAbs, ← w333736]
    push_cast; ring
  refine ⟨d, A', B', hd, rfl, rfl, w418967, hD', ?_, ?_, w267459 hI hd hD'⟩
  · have hJX : (d : ℝ) ^ 12 * N * J ≤ X * J := by
      rw [← habs, mul_comm X]
      exact hle.trans (mul_le_mul_of_nonneg_right w269974 (by linarith))
    exact le_of_mul_le_mul_right hJX (by exact_mod_cast w513829)
  · have := Nat.le_of_dvd (by positivity) hdvd
    calc Y < n := w515559
      _ ≤ 36 * (d : ℝ) * (J : ℝ) ^ 3 := by exact_mod_cast this

end w387988.w007212
