module

public import P.M38247

@[expose] public section

namespace w387988.w007212

open w387988.w304991

private theorem w388961 {p : ℕ} (hp : p.Prime) (A B : ℤ) :
    w907883 p A B = (w160820 A B).natAbs.factorization p := by
  rw [w907883, padicValInt, Nat.factorization_def _ hp]

private theorem w075117 {A B : ℤ} {p : ℕ} (hp : p.Prime) (hD : w160820 A B ≠ 0)
    (k : ℕ) : (p : ℤ) ^ k ∣ w160820 A B ↔ k ≤ w907883 p A B := by
  rw [w388961 hp, ← hp.pow_dvd_iff_le_factorization (Int.natAbs_ne_zero.mpr hD),
    ← Int.natCast_dvd, Nat.cast_pow]

private theorem w257661 {A B : ℤ} {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p)
    (hA : (p : ℤ) ∣ A) (hD : (p : ℤ) ∣ w160820 A B) : (p : ℤ) ∣ B := by
  have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have w227544 : (p : ℤ) ∣ 27 * B ^ 2 := by
    simpa [w160820] using dvd_sub hD (dvd_mul_of_dvd_right (dvd_pow hA three_ne_zero) 4)
  rcases hpz.dvd_or_dvd w227544 with h | h
  · have w353514 : p ∣ 3 ^ 3 := by exact_mod_cast h
    have := Nat.le_of_dvd (by norm_num) (hp.dvd_of_dvd_pow w353514)
    omega
  · exact hpz.dvd_of_dvd_pow h

private theorem w502492 {A B : ℤ} {p : ℕ} (hp : p.Prime)
    (hD : w160820 A B ≠ 0) : w059455 p A B ≤ w907883 p A B := by
  unfold w059455
  split_ifs with h5 w105227 hA
  · exact Nat.zero_le _
  · rw [← w075117 hp hD]
    have hB := w257661 hp (not_lt.mp h5) hA w105227
    exact dvd_add (dvd_mul_of_dvd_right ((pow_dvd_pow _ (by norm_num)).trans
      (pow_dvd_pow_of_dvd hA 3)) 4) (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hB 2) 27)
  · rwa [← w075117 hp hD, pow_one]
  · exact Nat.zero_le _

private theorem w650257 {A B : ℤ} {p : ℕ} (hp : p.Prime)
    (hD : w160820 A B ≠ 0) :
    (w825106 A B).factorization p = w059455 p A B := by
  have hN : (w160820 A B).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hD
  have w462571 (q : ℕ) : (if (q : ℤ) ∣ A then q ^ 2 else q) = q ^ (if (q : ℤ) ∣ A then 2 else 1) := by
    split_ifs <;> simp
  have hprime {q : ℕ} (hq : q ∈ (w160820 A B).natAbs.primeFactors.filter (5 ≤ ·)) : q.Prime :=
    Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1
  rw [w825106, Finset.prod_congr rfl fun q _ => w462571 q,
    Nat.factorization_prod fun q hq => pow_ne_zero _ (hprime hq).ne_zero, Finsupp.finsetSum_apply,
    Finset.sum_congr rfl fun q hq => by rw [(hprime hq).factorization_pow, Finsupp.single_apply],
    Finset.sum_ite_eq']
  simp only [w059455, Finset.mem_filter, Nat.mem_primeFactors, ne_eq, hN, not_false_eq_true,
    and_true, Int.natCast_dvd, hp, true_and]
  by_cases h5 : p < 5
  · have w095809 : ¬ 5 ≤ p := by omega
    simp [h5, w095809]
  · simp [h5, not_lt.mp h5]

private theorem w519566 {A B : ℤ} (hD : w160820 A B ≠ 0) :
    w825106 A B ∣ (w160820 A B).natAbs := by
  have hN' : w825106 A B ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun q hq => by
      have := (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1).ne_zero
      split_ifs <;> positivity
  refine (Nat.factorization_le_iff_dvd hN' (Int.natAbs_ne_zero.mpr hD)).mp fun p => ?_
  by_cases hp : p.Prime
  · rw [w650257 hp hD, ← w388961 hp]
    exact w502492 hp hD
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

private theorem w921042 {m p : ℕ} (hp : p.Prime) (hm : m ≠ 0) :
    p ^ 3 ∣ m ^ 2 ↔ p ^ 2 ∣ m := by
  rw [hp.pow_dvd_iff_le_factorization (pow_ne_zero 2 hm), hp.pow_dvd_iff_le_factorization hm,
    Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
  omega

private theorem w704012 {A B : ℤ} {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p)
    (hA : (p : ℤ) ∣ A) : (p : ℤ) ^ 3 ∣ w160820 A B ↔ (p : ℤ) ^ 2 ∣ B := by
  rw [w160820, dvd_add_right (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hA 3) 4)]
  rcases eq_or_ne B 0 with rfl | hB
  · simp
  have hcop : (p ^ 3).Coprime 27 :=
    Nat.Coprime.pow_left 3 ((Nat.coprime_primes hp Nat.prime_three).mpr (by omega) |>.pow_right 3)
  rw [← Nat.cast_pow, ← Nat.cast_pow, Int.natCast_dvd, Int.natCast_dvd, Int.natAbs_mul,
    Int.natAbs_pow, show Int.natAbs 27 = 27 from rfl, hcop.dvd_mul_left,
    w921042 hp (Int.natAbs_ne_zero.mpr hB)]

private theorem w652581 {A B : ℤ} {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p)
    (hD : w160820 A B ≠ 0) : w638880 p A B ↔ 1 ≤ w670146 p A B := by
  have hdvd := w075117 hp hD
  have hnot : ¬ p < 5 := by omega
  simp only [w638880, w670146, w059455, hnot, false_or, ↓reduceIte]
  by_cases w105227 : (p : ℤ) ∣ w160820 A B
  · have h1 := (hdvd 1).mp (by rwa [pow_one])
    by_cases hA : (p : ℤ) ∣ A
    · have h2 : (p : ℤ) ^ 2 ∣ w160820 A B := by
        have := w502492 hp hD
        simp only [w059455, hnot, w105227, hA, ↓reduceIte] at this
        exact (hdvd 2).mpr this
      simp only [w105227, hA, ↓reduceIte, h2, true_and, forall_const, ← w704012 hp h5 hA,
        hdvd]
      omega
    · simp only [w105227, hA, ↓reduceIte, IsEmpty.forall_iff, and_true, hdvd]
      omega
  · have h0 : w907883 p A B = 0 := by
      by_contra h
      have h1 := (hdvd 1).mpr (by omega)
      rw [pow_one] at h1
      exact w105227 h1
    simp only [w105227, ↓reduceIte, h0]
    exact iff_of_false (fun h => w105227 (dvd_of_mul_right_dvd (by simpa [pow_two] using h.1)))
      (by omega)

theorem w466443 : w816764 := by
  intro A B hD
  have hdvd := w519566 hD
  refine ⟨Nat.mul_div_cancel' hdvd, fun p hp => ⟨?_, Nat.sub_add_cancel
    (w502492 hp hD), w650257 hp hD,
    fun h5 => w652581 hp h5 hD⟩⟩
  rw [w397755, Nat.factorization_div hdvd, Finsupp.tsub_apply,
    w650257 hp hD, ← w388961 hp, w670146]

end w387988.w007212
