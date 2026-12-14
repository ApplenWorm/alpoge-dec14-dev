module
public import P.M12001

namespace w387988

open w351061

private theorem w052941 {A B : ℤ} : w087594 (0 : w131508 A B) = 0 := rfl

private theorem w072420 (w969528 : w747254) {A B : ℤ} (hD : w160820 A B ≠ 0)
    {P : w131508 A B} {p r : ℕ} (hp : p.Prime) (hr : p ∣ w087594 (r • P)) (j : ℕ) :
    p ∣ w087594 ((j * r) • P) := by
  induction j with
  | zero => simp [w052941]
  | succ j ih =>
    rw [Nat.succ_mul, add_smul]
    exact (w969528 A B hD p hp _ _ ih hr).2

private theorem w709924 (w969528 : w747254) {A B : ℤ} (hD : w160820 A B ≠ 0)
    {P : w131508 A B} {p a b : ℕ} (hp : p.Prime) (hab : b ≤ a) (ha : p ∣ w087594 (a • P))
    (hb : p ∣ w087594 (b • P)) : p ∣ w087594 ((a - b) • P) := by
  have hneg := (w969528 A B hD p hp _ _ hb hb).1
  have h := (w969528 A B hD p hp _ _ ha hneg).2
  have he : a • P + -(b • P) = (a - b) • P := by
    conv_lhs => rw [← Nat.sub_add_cancel hab, add_smul]
    exact add_neg_cancel_right _ _
  rwa [he] at h

private theorem w081071 (w969528 : w747254) {A B : ℤ} (hD : w160820 A B ≠ 0)
    {P : w131508 A B} {p r : ℕ} (hp : p.Prime) (hr0 : 0 < r) (hr : p ∣ w087594 (r • P))
    (w159613 : ∀ k, 0 < k → k < r → ¬ p ∣ w087594 (k • P)) :
    ∀ k, 0 < k → p ∣ w087594 (k • P) → r ∣ k := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk hpk
    rcases lt_trichotomy k r with hlt | heq | hgt
    · exact absurd hpk (w159613 k hk hlt)
    · exact heq ▸ dvd_refl r
    · have hsub := w709924 w969528 hD hp hgt.le hpk hr
      have hr' := ih (k - r) (by omega) (by omega) hsub
      have := Nat.dvd_add hr' (dvd_refl r)
      rwa [Nat.sub_add_cancel hgt.le] at this

private theorem w267349 (w641307 : w308175) {A B : ℤ} {p : ℕ} (hp : p.Prime)
    (Q : w131508 A B) (hpQ : p ∣ w087594 Q) : p ^ 2 ∣ w087594 Q := by
  cases Q with
  | zero => exact dvd_zero _
  | some x y h =>
    have heq : y ^ 2 = x ^ 3 + A * x + B := by
      have h1 := h.1
      rw [WeierstrassCurve.Affine.equation_iff] at h1
      simpa [w923474] using h1
    obtain ⟨b, hb, -⟩ := w641307 A B x y heq
    change p ∣ x.den at hpQ
    change p ^ 2 ∣ x.den
    rw [hb] at hpQ ⊢
    exact pow_dvd_pow_of_dvd (hp.dvd_of_dvd_pow hpQ) 2

private theorem w258195 (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) (X : ℕ)
    (h : ∀ p ∈ s, p ^ 2 ∣ X) : ∏ p ∈ s, p ^ 2 ∣ X := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have w217862 : ∀ p ∈ s, p.Prime := fun p hp' => hs p (Finset.mem_insert_of_mem hp')
    have hcop : Nat.Coprime (a ^ 2) (∏ p ∈ s, p ^ 2) := by
      refine Nat.Coprime.prod_right fun q hq => ?_
      refine Nat.Coprime.pow 2 2 ?_
      rw [Nat.coprime_primes (hs a (Finset.mem_insert_self a s)) (w217862 q hq)]
      rintro rfl
      exact ha hq
    exact hcop.mul_dvd_of_dvd_of_dvd (h a (Finset.mem_insert_self a s))
      (ih w217862 fun p hp' => h p (Finset.mem_insert_of_mem hp'))

public theorem w527827 : w397641 := by
  intro w969528 w641307 A B hD P _ n hn w536946
  have w728137 : w856042 (w087594 (n • P)) ^ 2 =
      ∏ p ∈ (w087594 (n • P)).primeFactors, p ^ 2 := by
    unfold w856042
    exact (Finset.prod_pow _ _ _).symm
  rw [w728137]
  refine w258195 _ (fun p hp => (Nat.mem_primeFactors.mp hp).1) _ ?_
  intro p hp
  obtain ⟨hpp, hpn, -⟩ := Nat.mem_primeFactors.mp hp
  have hex : ∃ m, 0 < m ∧ p ∣ w087594 (m • P) := by
    obtain ⟨m, hm0, -, hm⟩ := w536946 p hpp hpn
    exact ⟨m, hm0, hm⟩
  classical
  let r := Nat.find hex
  have hr : 0 < r ∧ p ∣ w087594 (r • P) := Nat.find_spec hex
  have w159613 : ∀ k, 0 < k → k < r → ¬ p ∣ w087594 (k • P) :=
    fun k hk w370123 hpk => Nat.find_min hex w370123 ⟨hk, hpk⟩
  have w157548 := w081071 w969528 hD hpp hr.1 hr.2 w159613
  have hrn : r ∣ n := w157548 n (by omega) hpn
  have w581739 : r < n := by
    obtain ⟨m, hm0, hmn, hm⟩ := w536946 p hpp hpn
    exact lt_of_le_of_lt (Nat.le_of_dvd hm0 (w157548 m hm0 hm)) hmn
  obtain ⟨t, ht⟩ := hrn
  have w342257 : 2 ≤ t := by
    rcases Nat.lt_or_ge t 2 with h | h
    · interval_cases t <;> simp_all
    · exact h
  set l := t.minFac with hl
  have w159769 : l.Prime := Nat.minFac_prime (by omega)
  have hlt : l ∣ t := Nat.minFac_dvd t
  have hln : l ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨w159769, ht ▸ dvd_mul_of_dvd_right hlt r, by omega⟩
  refine dvd_trans ?_ (Finset.dvd_prod_of_mem _ hln)
  apply w267349 w641307 hpp
  obtain ⟨u, hu⟩ := hlt
  have hnl : n / l = u * r := by
    rw [ht, hu, mul_comm l u, ← mul_assoc, Nat.mul_div_cancel _ w159769.pos, mul_comm]
  rw [hnl]
  exact w072420 w969528 hD hpp hr.2 u

end w387988
