module
public import P.M38247

@[expose] public section

namespace w387988.w007212

open w387988.w304991

private theorem w839310 (d : ℕ) (A B : ℤ) :
    w160820 ((d : ℤ) ^ 4 * A) ((d : ℤ) ^ 6 * B) = (d : ℤ) ^ 12 * w160820 A B := by
  unfold w160820; ring

private theorem w041221 {p d : ℕ} (hp : p.Prime) (hpd : ¬ p ∣ d) (k m : ℕ)
    (X : ℤ) : (p : ℤ) ^ k ∣ (d : ℤ) ^ m * X ↔ (p : ℤ) ^ k ∣ X := by
  refine ⟨fun h => ?_, fun h => h.mul_left _⟩
  have hcop : IsCoprime ((p : ℤ) ^ k) ((d : ℤ) ^ m) := by
    rw [← Nat.cast_pow, ← Nat.cast_pow, Nat.isCoprime_iff_coprime]
    exact Nat.Coprime.pow k m ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpd)
  exact hcop.dvd_of_dvd_mul_left h

private theorem w423195 {p d : ℕ} (hp : p.Prime) (hpd : ¬ p ∣ d) (m : ℕ) (X : ℤ) :
    (p : ℤ) ∣ (d : ℤ) ^ m * X ↔ (p : ℤ) ∣ X := by
  simpa using w041221 hp hpd 1 m X

private theorem w473115 {p d : ℕ} (hp : p.Prime) (hpd : ¬ p ∣ d) {A B : ℤ}
    (hD : w160820 A B ≠ 0) :
    w907883 p ((d : ℤ) ^ 4 * A) ((d : ℤ) ^ 6 * B) = w907883 p A B := by
  have := Fact.mk hp
  have hd : (d : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (by rintro rfl; exact hpd (dvd_zero p))
  have hnd : ¬ (p : ℤ) ∣ (d : ℤ) ^ 12 := by
    simpa using (w423195 hp hpd 12 1).not.mpr (by exact_mod_cast hp.not_dvd_one)
  rw [w907883, w907883, w839310, padicValInt.mul (pow_ne_zero _ hd) hD,
    padicValInt.eq_zero_of_not_dvd hnd, zero_add]

private theorem w044418 {p d : ℕ} (hp : p.Prime) (hpd : ¬ p ∣ d) {A B : ℤ}
    (hD : w160820 A B ≠ 0) :
    w670146 p ((d : ℤ) ^ 4 * A) ((d : ℤ) ^ 6 * B) = w670146 p A B := by
  simp only [w670146, w059455, w473115 hp hpd hD, w839310,
    w423195 hp hpd]

private theorem w597694 {p d : ℕ} (hp : p.Prime) (hpd : ¬ p ∣ d) {A B : ℤ}
    (h : w638880 p ((d : ℤ) ^ 4 * A) ((d : ℤ) ^ 6 * B)) : w638880 p A B := by
  simpa only [w638880, w839310, w423195 hp hpd,
    w041221 hp hpd] using h

private theorem w317231 {d J : ℕ} (hd : d ≠ 0) (w513829 : J ≠ 0) (p : ℕ) :
    (36 * d * J ^ 3).factorization p =
      (36 : ℕ).factorization p + d.factorization p + 3 * J.factorization p := by
  rw [Nat.factorization_mul (by positivity) (pow_ne_zero _ w513829),
    Nat.factorization_mul (by norm_num) hd, Nat.factorization_pow]
  simp

private theorem w037140 (hI : w816764) {A B : ℤ} (hD : w160820 A B ≠ 0) :
    w397755 A B ≠ 0 := by
  intro h
  have w333736 := (hI A B hD).1
  rw [h, mul_zero, eq_comm, Int.natAbs_eq_zero] at w333736
  exact hD w333736

private theorem w745688 (f : ℕ → ℤ → ℤ → ℕ) (p e : ℕ) (A B : ℤ) :
    0 ≤ w121017 f p e A B := by
  unfold w121017
  split_ifs <;> positivity

private theorem w888845 (hI : w816764) (f : ℕ → ℤ → ℤ → ℕ) {d : ℕ} {A' B' : ℤ}
    (hd : 1 ≤ d) (hD : w160820 A' B' ≠ 0) {p e : ℕ} (hp : p.Prime) (he : 1 ≤ e)
    (hs : w996587 p e ((d : ℤ) ^ 4 * A') ((d : ℤ) ^ 6 * B') ≠ 0) :
    e ≤ (36 * d * w397755 A' B' ^ 3).factorization p ∧
      w121017 f p e ((d : ℤ) ^ 4 * A') ((d : ℤ) ^ 6 * B') ≤
        (p : ℝ) ^ (w397755 A' B').factorization p := by
  obtain ⟨w271607, -, -, w096069⟩ := (hI A' B' hD).2 p hp
  have w513829 := w037140 hI hD
  have hM := w317231 (by omega : d ≠ 0) w513829 p
  have w859713 : p < 5 → 2 ≤ (36 : ℕ).factorization p := fun h5 => by
    rw [← hp.pow_dvd_iff_le_factorization (by norm_num)]
    interval_cases p <;> first | (norm_num at hp; done) | norm_num
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_lt.le
  rcases Nat.lt_or_ge e 2 with w441559 | w441559
  · obtain rfl : e = 1 := by omega
    have w401429 : w638880 p ((d : ℤ) ^ 4 * A') ((d : ℤ) ^ 6 * B') := by
      by_contra h
      simp [w996587, h] at hs
    refine ⟨?_, by simpa [w121017] using one_le_pow₀ hp1⟩
    by_cases h5 : p < 5
    · have := w859713 h5
      omega
    by_cases hpd : p ∣ d
    · have := (hp.dvd_iff_one_le_factorization (by omega)).mp hpd
      omega
    · have := (w096069 (by omega)).mp (w597694 hp hpd w401429)
      omega
  · have w713276 : ¬ (e = 0) ∧ ¬ (e = 1) := by omega
    simp only [w996587, w713276.1, w713276.2, ↓reduceIte] at hs
    split_ifs at hs with hc
    · obtain ⟨-, w401429, w418967, hidx⟩ := hc
      have hpd : ¬ p ∣ d := by
        rintro ⟨k, rfl⟩
        exact w418967 ⟨Dvd.intro (k ^ 4 * A') (by push_cast; ring),
          Dvd.intro (k ^ 6 * B') (by push_cast; ring)⟩
      rw [w044418 hp hpd hD, ← w271607]         at hidx
      refine ⟨?_, ?_⟩
      · by_cases h5 : p < 5
        · have := w859713 h5
          omega
        · have := (w096069 (by omega)).mp (w597694 hp hpd w401429)
          omega
      · simp only [w121017, show ¬ e < 2        by omega, ↓reduceIte]
        rw [← hidx, Nat.add_sub_cancel]
        exact div_le_self (by positivity) (one_le_pow₀ hp1)
    · exact absurd rfl hs

private theorem w111983 (n : ℕ) {J : ℕ} (w513829 : J ≠ 0) :
    ∏ p ∈ n.primeFactors, p ^ J.factorization p ∣ J := by
  conv_rhs => rw [← Nat.prod_factorization_pow_eq_self w513829,
    Finsupp.prod_of_support_subset (s := n.primeFactors ∪ J.factorization.support) _
      Finset.subset_union_right _ fun _ _ => pow_zero _]
  exact Finset.prod_dvd_prod_of_subset _ _ _ Finset.subset_union_left

theorem w049433 : w497797 := by
  intro hI f d A' B' hd _ hD n hn hs
  have w513829 := w037140 hI hD
  rw [w824164, Finsupp.prod, Nat.support_factorization, Finset.prod_ne_zero_iff] at hs
  have hloc := fun p (hp : p ∈ n.primeFactors) =>
    w888845 hI f hd hD (Nat.prime_of_mem_primeFactors hp)
      (((Nat.prime_of_mem_primeFactors hp).dvd_iff_one_le_factorization (by omega)).mp
        (Nat.dvd_of_mem_primeFactors hp)) (hs p hp)
  refine ⟨(Nat.factorization_le_iff_dvd (by omega)
    (mul_ne_zero (mul_ne_zero (by norm_num) (by omega)) (pow_ne_zero _ w513829))).mp ?_, ?_⟩
  · rw [Finsupp.le_def]
    intro p
    by_cases hp : p ∈ n.primeFactors
    · exact (hloc p hp).1
    · rw [← Nat.support_factorization, Finsupp.notMem_support_iff] at hp
      simp [hp]
  · calc w828620 f n ((d : ℤ) ^ 4 * A') ((d : ℤ) ^ 6 * B')
        = ∏ p ∈ n.primeFactors,
            w121017 f p (n.factorization p) ((d : ℤ) ^ 4 * A') ((d : ℤ) ^ 6 * B') := by
          rw [w828620, Finsupp.prod, Nat.support_factorization]
      _ ≤ ∏ p ∈ n.primeFactors, (p : ℝ) ^ (w397755 A' B').factorization p :=
          Finset.prod_le_prod₀ (fun p _ => w745688 f _ _ _ _) fun p hp => (hloc p hp).2
      _ ≤ w397755 A' B' := by
          exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero w513829) (w111983 n w513829)

end w387988.w007212
