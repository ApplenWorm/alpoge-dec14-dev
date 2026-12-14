module
public import P.M70379
public import P.M49491
public import P.M95508

@[expose] public section

namespace w387988

private lemma w584544 {p m : ℕ} (hp : p.Prime) (hm : m < p ^ 2) :
    (Nat.factorial m).factorization p = m / p := by
  rcases Nat.eq_zero_or_pos m with rfl | hm0
  · simp
  rw [Nat.factorization_factorial hp (b := 2) (Nat.log_lt_of_lt_pow hm0.ne' hm)]
  simp

private lemma w298421 {s : Finset ℕ} (hs : ∀ q ∈ s, q.Prime) (f : ℕ → ℕ) (p : ℕ) :
    (∏ q ∈ s, q ^ f q).factorization p = if p ∈ s then f p else 0 := by
  rw [Nat.factorization_prod fun q hq => pow_ne_zero _ (hs q hq).ne_zero, Finset.sum_apply']
  split_ifs with hps
  · rw [Finset.sum_eq_single p (fun q hq hqp => by
        simp [Nat.factorization_pow, (hs q hq).factorization, hqp]) (by simp [hps])]
    simp [Nat.factorization_pow, (hs p hps).factorization]
  · refine Finset.sum_eq_zero fun q hq => ?_
    have hqp : q ≠ p := fun h => hps (h ▸ hq)
    simp [Nat.factorization_pow, (hs q hq).factorization, hqp]
private lemma w292146 {n d k y p : ℕ} (hn : 0 < n) (hp : p.Prime) (hcop : p.Coprime d)
    (hy : w674551 n d k = y ^ 2) (w121855 : k ≤ w122886 n d k) (hsq : w122886 n d k < p ^ 2) :
    (w674551 n d k).factorization p ≤ (Nat.factorial k).factorization p +
      ((Nat.factorial k).factorization p - 2 * (Nat.factorial (k / 2)).factorization p) := by
  have w618824 : k < p ^ 2 := lt_of_le_of_lt w121855 hsq
  have w157548 : k / 2 / p = k / p / 2 := by
    rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, mul_comm]
  rw [w584544 hp w618824,
    w584544 hp (lt_of_le_of_lt (Nat.div_le_self _ _) w618824), w157548]
  have hlo := w204119 n k hp.pos hcop
  have hhi := w686336 n k hp.pos hcop
  have hcard := w430530 k hn hp hsq
  have heven : (w674551 n d k).factorization p = 2 * y.factorization p := by
    rw [hy, Nat.factorization_pow]
    simp
  omega

private lemma w288912 {n d k p : ℕ} (hn : 0 < n) (hp : p.Prime) (hpd : ¬ p ∣ d)
    (w487474 : p ≤ Nat.sqrt (w122886 n d k)) :
    (w674551 n d k).factorization p ≤
      (Nat.factorial k).factorization p + (w874638 (w122886 n d k)).factorization p := by
  have hmem : p ∈ (Finset.range (Nat.sqrt (w122886 n d k) + 1)).filter Nat.Prime :=
    Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.lt_succ_of_le w487474), hp⟩
  have hS : (w874638 (w122886 n d k)).factorization p = Nat.log p (w122886 n d k) := by
    unfold w874638
    rw [w298421 (fun q hq => (Finset.mem_filter.1 hq).2)]
    simp [hmem]
  rw [hS]
  exact w621338 k hn hp hpd
theorem w837045 {n d k y : ℕ} (hn : 0 < n) (hd : 0 < d) (hnd : n.Coprime d)
    (hy : w674551 n d k = y ^ 2) (hH : w122886 n d k * w122886 n d k < k ^ 3) :
    w674551 n d k * ∏ p ∈ d.primeFactors, p ^ (Nat.factorial k).factorization p ∣
      Nat.factorial k * (Nat.factorial k / Nat.factorial (k / 2) ^ 2) * w874638 (w122886 n d k) := by
  have hk : 0 < k := by
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp at hH
    · exact hk
  have w121855 : k ≤ w122886 n d k := by
    have := Nat.le_mul_of_pos_right (k - 1) hd
    unfold w122886
    omega
  have w499313 : w572863 n d k y 2 := ⟨hn, hd, hnd, le_rfl, hy⟩
  have w671926 : w674551 n d k ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ =>
    Nat.pos_iff_ne_zero.1 (lt_of_lt_of_le hn (Nat.le_add_right _ _))
  have hD0 : ∏ p ∈ d.primeFactors, p ^ (Nat.factorial k).factorization p ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun p hp => pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp).ne_zero
  have w785925 : Nat.factorial (k / 2) ^ 2 ∣ Nat.factorial k := by
    rw [sq]
    exact (Nat.factorial_mul_factorial_dvd_factorial_add _ _).trans (Nat.factorial_dvd_factorial (by omega))
  have w819175 : Nat.factorial k / Nat.factorial (k / 2) ^ 2 ≠ 0 :=
    (Nat.div_pos (Nat.le_of_dvd (Nat.factorial_pos _) w785925) (by positivity)).ne'
  have hS0 : w874638 (w122886 n d k) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun p hp => pow_ne_zero _ (Finset.mem_filter.1 hp).2.ne_zero
  rw [← Nat.factorization_le_iff_dvd (mul_ne_zero w671926 hD0)
    (mul_ne_zero (mul_ne_zero (Nat.factorial_ne_zero _) w819175) hS0)]
  intro p
  by_cases hp : p.Prime
  swap
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
  rw [Nat.factorization_mul w671926 hD0, Nat.factorization_mul (mul_ne_zero (Nat.factorial_ne_zero _) w819175) hS0,
    Nat.factorization_mul (Nat.factorial_ne_zero _) w819175, Nat.factorization_div w785925, Nat.factorization_pow]
  simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.coe_tsub, Pi.sub_apply, Finsupp.smul_apply, smul_eq_mul]
  rw [w298421 (fun q hq => Nat.prime_of_mem_primeFactors hq)]
  have w348618 : (if p ∈ d.primeFactors then (Nat.factorial k).factorization p else 0) ≤
      (Nat.factorial k).factorization p := by
    split_ifs <;> omega
  by_cases hA : (w674551 n d k).factorization p = 0
  · rw [hA]
    omega
  have hpd : ¬ p ∣ d := by
    intro hpd
    refine hA (Nat.factorization_eq_zero_of_not_dvd fun w840784 => ?_)
    rw [w674551, (Nat.Prime.prime hp).dvd_finsetProd_iff] at w840784
    obtain ⟨i, -, hi⟩ := w840784
    have hpn : p ∣ n := (Nat.dvd_add_left (dvd_mul_of_dvd_right hpd i)).1 hi
    exact hp.one_lt.ne' (Nat.eq_one_of_dvd_coprimes hnd hpn hpd)
  have hpk : p < k := lt_of_not_ge fun hkp =>
    hA (Nat.factorization_eq_zero_of_not_dvd (w039365 w499313 hp hkp hH))
  have w105227 : p ∉ d.primeFactors := fun h => hpd (Nat.dvd_of_mem_primeFactors h)
  simp only [w105227, ite_false]
  have hcop : p.Coprime d := (Nat.Prime.coprime_iff_not_dvd hp).2 hpd
  by_cases hsq : w122886 n d k < p ^ 2
  · have := w292146 hn hp hcop hy w121855 hsq
    omega
  · have := w288912 hn hp hpd (Nat.le_sqrt'.2 (not_lt.1 hsq))
    omega
end w387988
