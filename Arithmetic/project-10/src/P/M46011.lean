module

public import P.M38247

@[expose] public section

namespace w387988.w007212

open w387988.w304991 MonoidAlgebra

private theorem w198933 {p : ℕ} {A B : ℤ}
    (h : ¬ w448887 p A B) : (p : ℤ) ^ 2 ∣ w160820 A B := by
  obtain ⟨hA, hB⟩ : (p : ℤ) ^ 4 ∣ A ∧ (p : ℤ) ^ 6 ∣ B := by simpa [w448887] using h
  have hA' : (p : ℤ) ^ 2 ∣ A ^ 3 :=
    ((pow_dvd_pow _ (by norm_num)).trans hA).trans (dvd_pow_self A three_ne_zero)
  have hB' : (p : ℤ) ^ 2 ∣ B ^ 2 :=
    ((pow_dvd_pow _ (by norm_num)).trans hB).trans (dvd_pow_self B two_ne_zero)
  exact dvd_add (dvd_mul_of_dvd_right hA' 4) (dvd_mul_of_dvd_right hB' 27)

private theorem w120959 {p : ℕ} {A B : ℤ} (h : ¬ w448887 p A B) :
    w638880 p A B := by
  obtain ⟨-, hB⟩ : (p : ℤ) ^ 4 ∣ A ∧ (p : ℤ) ^ 6 ∣ B := by simpa [w448887] using h
  exact Or.inr ⟨w198933 h,
    fun _ ↦ (pow_dvd_pow _ (by norm_num)).trans hB⟩

private noncomputable def w462442 (f : ℕ → ℤ → ℤ → ℕ) (A B : ℤ) (p e : ℕ) : MonoidAlgebra ℝ ℝ :=
  single (w121017 f p e A B) (w996587 p e A B : ℝ)

private theorem w160510 (f : ℕ → ℤ → ℤ → ℕ) (A B : ℤ) (p : ℕ) : w462442 f A B p 0 = 1 := by
  simp [w462442, w121017, w996587, one_def]

private theorem w557830 (f : ℕ → ℤ → ℤ → ℕ) (A B : ℤ) (n : ℕ) :
    n.factorization.prod (w462442 f A B) = single (w828620 f n A B) (w824164 n A B : ℝ) := by
  change (n.factorization.prod fun p e ↦ single (w121017 f p e A B) (w996587 p e A B : ℝ)) = _
  rw [finsuppProd_single]
  simp [w828620, w824164, Finsupp.prod]

private noncomputable def w604323 (φ : ℝ → ℝ) (x : MonoidAlgebra ℝ ℝ) : ℝ :=
  Finsupp.linearCombination ℝ φ x.coeff

private theorem w600535 (φ : ℝ → ℝ) (v a : ℝ) :
    w604323 φ (single v a) = a * φ v := by
  simp [w604323, coeff_single, Finsupp.linearCombination_single]

private theorem w656116 {ι : Type*} (φ : ℝ → ℝ) (s : Finset ι)
    (x : ι → MonoidAlgebra ℝ ℝ) : w604323 φ (∑ i ∈ s, x i) = ∑ i ∈ s, w604323 φ (x i) := by
  simp [w604323, coeff_sum, map_sum]

private theorem w036833 (hI : w816764) {A B : ℤ}
    (hD : w160820 A B ≠ 0) {p : ℕ} (hp : p.Prime) (hs : w638880 p A B) :
    p ^ (w670146 p A B + 2) ∣ 36 * (w160820 A B).natAbs ^ 3 := by
  obtain ⟨w513829, hloc⟩ := hI A B hD
  obtain ⟨hfac, -, -, w096069⟩ := hloc p hp
  have hpi : p ^ w670146 p A B ∣ (w160820 A B).natAbs :=
    (hfac ▸ Nat.ordProj_dvd (w397755 A B) p).trans (Dvd.intro_left _ w513829)
  rw [pow_add]
  by_cases h5 : p < 5
  · have w859713 : p ^ 2 ∣ 36 := by
      have := hp.two_le
      interval_cases p <;> first | decide | exact absurd hp (by norm_num)
    rw [mul_comm]
    exact mul_dvd_mul w859713 (hpi.trans (dvd_pow_self _ three_ne_zero))
  · have h1 : w670146 p A B ≠ 0 := by have := (w096069 (by omega)).mp hs; omega
    have w105227 : p ∣ (w160820 A B).natAbs := (dvd_pow_self p h1).trans hpi
    rw [show (w160820 A B).natAbs ^ 3 = (w160820 A B).natAbs * (w160820 A B).natAbs ^ 2 by
      ring]
    exact Dvd.dvd.mul_left (mul_dvd_mul hpi (pow_dvd_pow_of_dvd w105227 2)) 36

private theorem w042141 (hI : w816764) (f : ℕ → ℤ → ℤ → ℕ) {A B : ℤ}
    (hD : w160820 A B ≠ 0) {p : ℕ} (hp : p ∈ (36 * (w160820 A B).natAbs ^ 3).primeFactors) :
    ∑ e ∈ Finset.range ((36 * (w160820 A B).natAbs ^ 3).factorization p + 1),
        w462442 f A B p e =
      single ((p : ℝ) ^ w670146 p A B / (p : ℝ) ^ (if p < 5 then f p A B else 0))
        (w869347 (w448887 p A B)) := by
  have hp' := Nat.prime_of_mem_primeFactors hp
  have hM : 36 * (w160820 A B).natAbs ^ 3 ≠ 0 := (Nat.mem_primeFactors.mp hp).2.2
  obtain ⟨v, w573381⟩ := Nat.exists_eq_add_of_le'
    ((hp'.dvd_iff_one_le_factorization hM).mp (Nat.dvd_of_mem_primeFactors hp))
  rw [w573381, Finset.sum_range_succ', Finset.sum_range_succ']
  by_cases hs : w638880 p A B
  · have hlt : w670146 p A B < v := by
      have := (hp'.pow_dvd_iff_le_factorization hM).mp (w036833 hI hD hp' hs)
      omega
    rw [Finset.sum_eq_single_of_mem _ (Finset.mem_range.mpr hlt) fun e _ he ↦ by
      simp [w462442, w996587, Ne.symm he]]
    have h1 : w996587 p 1 A B = -1 := by simp [w996587, hs]
    have h2 :
        (w996587 p (w670146 p A B + 2) A B : ℝ) = w869347 (w448887 p A B) := by
      unfold w996587 w869347
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]
      by_cases hr : w448887 p A B
      · rw [ite_eq_left ⟨hD, hs, hr, rfl⟩, ite_eq_left hr, Int.cast_one]
      · rw [ite_eq_right fun h ↦ hr h.2.2.1, ite_eq_right hr, Int.cast_zero]
    have h3 : w121017 f p (w670146 p A B + 1 + 1) A B =
        (p : ℝ) ^ w670146 p A B / (p : ℝ) ^ (if p < 5 then f p A B else 0) := by
      simp [w121017]
    have h4 : w121017 f p 1 A B = 1 ∧ w121017 f p 0 A B = 1 ∧ w996587 p 0 A B = 1 := by
      simp [w121017, w996587]
    simp only [w462442, zero_add, h1, h2, h3, h4]
    rw [add_assoc, ← single_add]
    simp
  · have h5 : ¬ p < 5 := fun h ↦ hs (Or.inl h)
    have h0 : w670146 p A B = 0 := by
      have := mt (((hI A B hD).2 p hp').2.2.2 (by omega)).mpr hs
      omega
    have hr : w448887 p A B := fun h ↦ hs (w120959 (not_not.mpr h))
    simp [w462442, w996587, w121017, hs, h5, h0, hr, w869347]

private theorem w462164 {A B : ℤ} (hD : w160820 A B ≠ 0) :
    ∏ p ∈ (36 * (w160820 A B).natAbs ^ 3).primeFactors, w869347 (w448887 p A B) =
      w869347 (w102580 A B) := by
  have hM : 36 * (w160820 A B).natAbs ^ 3 ≠ 0 :=
    mul_ne_zero (by norm_num) (pow_ne_zero _ (Int.natAbs_ne_zero.mpr hD))
  by_cases h : w102580 A B
  · rw [w869347, ite_eq_left h]
    exact Finset.prod_eq_one fun p hp ↦ by
      rw [w869347,
        ite_eq_left (show w448887 p A B from h p (Nat.prime_of_mem_primeFactors hp))]
  · rw [w869347, ite_eq_right h]
    obtain ⟨p, hp, hnr⟩ : ∃ p, p.Prime ∧ ¬ w448887 p A B := by
      simpa [w102580, w448887] using h
    have w105227 : p ∣ (w160820 A B).natAbs := Int.natCast_dvd.mp
      ((dvd_pow_self (p : ℤ) two_ne_zero).trans (w198933 hnr))
    refine Finset.prod_eq_zero (i := p) (Nat.mem_primeFactors.mpr ⟨hp, ?_, hM⟩) ?_
    · exact (w105227.trans (dvd_pow_self _ three_ne_zero)).mul_left 36
    · rw [w869347, ite_eq_right hnr]

private theorem w596840 (hI : w816764) (f : ℕ → ℤ → ℤ → ℕ) {A B : ℤ}
    (hD : w160820 A B ≠ 0) :
    ∏ p ∈ (36 * (w160820 A B).natAbs ^ 3).primeFactors,
        ((p : ℕ) : ℝ) ^ w670146 p A B / (p : ℝ) ^ (if p < 5 then f p A B else 0) =
      ((|w160820 A B| : ℤ) : ℝ) / w481203 f A B := by
  set M := 36 * (w160820 A B).natAbs ^ 3
  have hM : M ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero _ (Int.natAbs_ne_zero.mpr hD))
  obtain ⟨w513829, hloc⟩ := hI A B hD
  have w632629 : w397755 A B ≠ 0 := right_ne_zero_of_mul (w513829.trans_ne (Int.natAbs_ne_zero.mpr hD))
  have w595136 : w825106 A B ≠ 0 :=
    left_ne_zero_of_mul (w513829.trans_ne (Int.natAbs_ne_zero.mpr hD))
  have w112325 : w397755 A B ∣ M :=
    ((Dvd.intro_left _ w513829).trans (dvd_pow_self _ three_ne_zero)).mul_left 36
  have w219502 : ∏ p ∈ M.primeFactors, p ^ w670146 p A B = w397755 A B := by
    conv_rhs => rw [← Nat.prod_factorization_pow_eq_self w632629]
    rw [Finsupp.prod_of_support_subset _ (by simpa using Nat.primeFactors_mono w112325 hM) _
      fun _ _ ↦ pow_zero _]
    exact Finset.prod_congr rfl fun p hp ↦ by rw [(hloc p (Nat.prime_of_mem_primeFactors hp)).1]
  have w398131 : ∏ p ∈ M.primeFactors, (p : ℝ) ^ (if p < 5 then f p A B else 0) =
      2 ^ f 2 A B * 3 ^ f 3 A B := by
    have hsub : ({2, 3} : Finset ℕ) ⊆ M.primeFactors := by
      simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff, Nat.mem_primeFactors]
      exact ⟨⟨Nat.prime_two, dvd_mul_of_dvd_left (by norm_num) _, hM⟩,
        ⟨Nat.prime_three, dvd_mul_of_dvd_left (by norm_num) _, hM⟩⟩
    rw [← Finset.prod_subset hsub fun p hp hn ↦ ?_, Finset.prod_pair (by norm_num)]
    · norm_num
    · have hp' := Nat.prime_of_mem_primeFactors hp
      have h5 : ¬ p < 5 := by
        intro h
        have := hp'.two_le
        interval_cases p <;> simp_all
        norm_num at hp'
      rw [ite_eq_right h5, pow_zero]
  have w521951 : ∏ p ∈ M.primeFactors, ((p : ℕ) : ℝ) ^ w670146 p A B = w397755 A B := by
    exact_mod_cast w219502
  rw [Finset.prod_div_distrib, w398131, w521951, ← Int.natCast_natAbs, ← w513829, w481203]
  push_cast
  field_simp

theorem w324250 : w323120 := by
  intro hI hP f A B hD φ
  have hM : 36 * (w160820 A B).natAbs ^ 3 ≠ 0 :=
    mul_ne_zero (by norm_num) (pow_ne_zero _ (Int.natAbs_ne_zero.mpr hD))
  have key := hP (MonoidAlgebra ℝ ℝ) (w462442 f A B) (w160510 f A B) _ hM
  rw [Finset.prod_congr rfl fun p hp ↦ w042141 hI f hD hp, prod_single] at key
  calc ∑ n ∈ (36 * (w160820 A B).natAbs ^ 3).divisors,
        (w824164 n A B : ℝ) * φ (w828620 f n A B)
      = w604323 φ (∑ n ∈ (36 * (w160820 A B).natAbs ^ 3).divisors,
          n.factorization.prod (w462442 f A B)) := by
        simp only [w656116, w557830, w600535]
    _ = _ := by
        rw [key, w600535, w462164 hD, w596840 hI f hD]

end w387988.w007212
