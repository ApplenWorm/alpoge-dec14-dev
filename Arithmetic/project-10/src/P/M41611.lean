module

public import P.M38247

@[expose] public section

namespace w387988.w007212

open w387988.w304991

private theorem w815439 {p : ℕ} (hp : p.Prime) (h : p < 5) :
    p = 2 ∨ p = 3 := by
  interval_cases p <;> first | omega | norm_num at hp

private theorem w505158 {p : ℕ} (hp : p.Prime) (h : p ∣ 36) : p < 5 := by
  rcases hp.dvd_mul.1 (show p ∣ 2 ^ 2 * 3 ^ 2 by norm_num [h]) with h2 | h3
  · have := Nat.le_of_dvd (by norm_num) (hp.dvd_of_dvd_pow h2); omega
  · have := Nat.le_of_dvd (by norm_num) (hp.dvd_of_dvd_pow h3); omega

private theorem w785668 {A B : ℤ} (hD : w160820 A B ≠ 0) {p e : ℕ}
    (hp : p.Prime) (he : e ≠ 0) (hs : w996587 p e A B ≠ 0) :
    p ^ e ∣ 36 * (w160820 A B).natAbs ^ 3 := by
  have := Fact.mk hp
  have hD' : (w160820 A B).natAbs ≠ 0 := Int.natAbs_ne_zero.2 hD
  have w107972 : p ^ w907883 p A B ∣ (w160820 A B).natAbs := pow_padicValNat_dvd
  have w740289 : p < 5 → p ^ 2 ∣ 36 := fun h5 => by
    rcases w815439 hp h5 with rfl | rfl <;> norm_num
  unfold w996587 at hs
  by_cases h1 : e = 1
  · subst h1
    have w401429 : w638880 p A B := by
      by_contra h
      simp [h] at hs
    rw [pow_one]
    rcases w401429 with h5 | ⟨h2, -⟩
    · exact ((dvd_pow_self p two_ne_zero).trans (w740289 h5)).mul_right _
    · have w105227 : p ∣ (w160820 A B).natAbs :=
        Int.ofNat_dvd_left.1 ((dvd_pow_self _ two_ne_zero).trans h2)
      exact (w105227.trans (dvd_pow_self _ three_ne_zero)).mul_left _
  · simp only [he, h1, ↓reduceIte] at hs
    have hc : w160820 A B ≠ 0 ∧ w638880 p A B ∧ w448887 p A B ∧
        w670146 p A B + 2 = e := by
      by_contra h
      simp [h] at hs
    obtain ⟨-, w401429, -, hk⟩ := hc
    have hle : e ≤ w907883 p A B + 2 := by
      rw [← hk, w670146]
      omega
    rcases w401429 with h5 | ⟨h2, -⟩
    · calc p ^ e ∣ p ^ (2 + w907883 p A B) := pow_dvd_pow p (by omega)
        _ = p ^ 2 * p ^ w907883 p A B := pow_add _ _ _
        _ ∣ 36 * (w160820 A B).natAbs ^ 3 :=
          mul_dvd_mul (w740289 h5) (w107972.trans (dvd_pow_self _ three_ne_zero))
    · have h2' : 2 ≤ w907883 p A B :=
        (padicValNat_dvd_iff_le hD').1 (Int.ofNat_dvd_left.1 (by exact_mod_cast h2))
      calc p ^ e ∣ p ^ (w907883 p A B * 3) := pow_dvd_pow p (by omega)
        _ = (p ^ w907883 p A B) ^ 3 := pow_mul _ _ _
        _ ∣ (w160820 A B).natAbs ^ 3 := pow_dvd_pow_of_dvd w107972 3
        _ ∣ 36 * (w160820 A B).natAbs ^ 3 := dvd_mul_left _ _

private theorem w164760 {A B : ℤ} (hD : w160820 A B ≠ 0) {n : ℕ} (hn : 1 ≤ n)
    (hs : w824164 n A B ≠ 0) : n ∣ 36 * (w160820 A B).natAbs ^ 3 := by
  have hM : 36 * (w160820 A B).natAbs ^ 3 ≠ 0 :=
    mul_ne_zero (by norm_num) (pow_ne_zero _ (Int.natAbs_ne_zero.2 hD))
  refine (Nat.factorization_prime_le_iff_dvd (by omega) hM).1 fun p hp => ?_
  by_cases he : n.factorization p = 0
  · rw [he]
    exact Nat.zero_le _
  · have hloc := Finsupp.prod_ne_zero_iff.1 hs p (Finsupp.mem_support_iff.2 he)
    exact (hp.pow_dvd_iff_le_factorization hM).1 (w785668 hD hp he hloc)

private theorem w239202 (p K : ℕ) (A B : ℤ) :
    ∑ e ∈ Finset.range (K + 1), (if w996587 p e A B ≠ 0 then 1 else 0) ≤ 3 := by
  calc _ ≤ ∑ e ∈ Finset.range (K + 1), ((if e = 0 then 1 else 0) + (if e = 1 then 1 else 0) +
        (if e = w670146 p A B + 2 then 1 else 0)) := by
        refine Finset.sum_le_sum fun e _ => ?_
        by_cases hs : w996587 p e A B = 0
        · simp [hs]
        · have : e = 0 ∨ e = 1 ∨ e = w670146 p A B + 2 := by
            by_contra h
            simp only [not_or] at h
            exact hs (by simp [w996587, h.1, h.2.1, Ne.symm h.2.2])
          rcases this with rfl | rfl | rfl <;> simp [hs]
    _ ≤ 1 + 1 + 1 := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
        gcongr <;> (rw [Finset.sum_ite_eq']; split_ifs <;> norm_num)

private theorem w167122 {A B : ℤ} (hD : w160820 A B ≠ 0)
    (hfac : w816764) (w728137 : w505822) :
    ((36 * (w160820 A B).natAbs ^ 3).divisors.filter fun n => w824164 n A B ≠ 0).card ≤
      9 * 3 ^ (w825106 A B).primeFactors.card := by
  set M := 36 * (w160820 A B).natAbs ^ 3 with w357003
  have hD' : (w160820 A B).natAbs ≠ 0 := Int.natAbs_ne_zero.2 hD
  have hM : M ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero _ hD')
  set g : ℕ → ℕ → ℕ := fun p e => if w996587 p e A B ≠ 0 then 1 else 0 with hg
  have hg0 : ∀ p, g p 0 = 1 := fun p => by simp [hg, w996587]
  have hcard : (M.divisors.filter fun n => w824164 n A B ≠ 0).card =
      ∑ n ∈ M.divisors, n.factorization.prod g := by
    rw [Finset.card_filter]
    refine Finset.sum_congr rfl fun n _ => ?_
    split_ifs with hs
    · exact (Finset.prod_eq_one fun p hp => by simp [hg, Finsupp.prod_ne_zero_iff.1 hs p hp]).symm
    · obtain ⟨p, hp, hp0⟩ :
          ∃ p ∈ n.factorization.support, w996587 p (n.factorization p) A B = 0 := by
        by_contra h
        push Not at h
        exact hs (Finsupp.prod_ne_zero_iff.2 h)
      exact (Finset.prod_eq_zero hp (by simp [hg, hp0])).symm
  have hsub : M.primeFactors ⊆ insert 2 (insert 3 (w825106 A B).primeFactors) := by
    intro p w729626
    obtain ⟨hp, hpdvd, -⟩ := Nat.mem_primeFactors.1 w729626
    by_cases h5 : p < 5
    · rcases w815439 hp h5 with rfl | rfl <;> simp
    · have w105227 : p ∣ (w160820 A B).natAbs := by
        rcases hp.dvd_mul.1 hpdvd with w859713 | w462571
        · exact absurd (w505158 hp w859713) h5
        · exact hp.dvd_of_dvd_pow w462571
      have w123776 : (w825106 A B).factorization p = w059455 p A B :=
        ((hfac A B hD).2 p hp).2.2.1
      have hpos : w059455 p A B ≠ 0 := by
        simp only [w059455, h5, Int.ofNat_dvd_left.2 w105227, ↓reduceIte]
        split_ifs <;> norm_num
      refine Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ?_)
      rw [← Nat.support_factorization, Finsupp.mem_support_iff, w123776]
      exact hpos
  calc (M.divisors.filter fun n => w824164 n A B ≠ 0).card
      = ∏ p ∈ M.primeFactors, ∑ e ∈ Finset.range (M.factorization p + 1), g p e := by
        rw [hcard, w728137 ℕ g hg0 M hM]
    _ ≤ 3 ^ M.primeFactors.card :=
        Finset.prod_le_pow_card _ _ _ fun p _ => w239202 p _ A B
    _ ≤ 3 ^ (2 + (w825106 A B).primeFactors.card) := by
        refine Nat.pow_le_pow_right (by norm_num) ?_
        refine (Finset.card_le_card hsub).trans ?_
        refine (Finset.card_insert_le _ _).trans ?_
        have := Finset.card_insert_le 3 (w825106 A B).primeFactors
        omega
    _ = 9 * 3 ^ (w825106 A B).primeFactors.card := by
        rw [pow_add]
        norm_num

theorem w095911 : w839955 := fun hfac w728137 _ _ hD =>
  ⟨fun _ hn hs => w164760 hD hn hs, w167122 hD hfac w728137⟩

end w387988.w007212
