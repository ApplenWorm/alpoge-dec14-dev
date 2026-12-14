module
public import P.M28414

@[expose] public section

noncomputable section
namespace w439130.w859866

namespace w940561

open ArithmeticFunction

def w748693 (k m : ℕ) : ℕ := ∏ p ∈ m.primeFactors with p ^ k ∣ m, p

theorem w101777 (k m : ℕ) :
    (w748693 k m).primeFactors = {p ∈ m.primeFactors | p ^ k ∣ m} :=
  Nat.primeFactors_prod fun _ hp => Nat.prime_of_mem_primeFactors (Finset.mem_filter.1 hp).1

theorem w884189 (k m : ℕ) : w748693 k m ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun _ hp =>
    (Nat.prime_of_mem_primeFactors (Finset.mem_filter.1 hp).1).ne_zero

theorem w367988 {k m : ℕ} (s : Finset ℕ) (hprime : ∀ p ∈ s, p.Prime)
    (hdvd : ∀ p ∈ s, p ^ k ∣ m) : ∏ p ∈ s, p ^ k ∣ m := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have hcop : (a ^ k).Coprime (∏ p ∈ s, p ^ k) := by
      refine Nat.Coprime.prod_right fun p hp => Nat.Coprime.pow _ _ ?_
      refine (Nat.coprime_primes (hprime a (Finset.mem_insert_self a s))
        (hprime p (Finset.mem_insert_of_mem hp))).2 ?_
      rintro rfl
      exact ha hp
    exact hcop.mul_dvd_of_dvd_of_dvd (hdvd a (Finset.mem_insert_self a s))
      (ih (fun p hp => hprime p (Finset.mem_insert_of_mem hp))
        (fun p hp => hdvd p (Finset.mem_insert_of_mem hp)))

theorem w272484 (k m : ℕ) : w748693 k m ^ k ∣ m := by
  unfold w748693
  rw [← Finset.prod_pow]
  exact w367988 _ (fun _ hp => Nat.prime_of_mem_primeFactors (Finset.mem_filter.1 hp).1)
    (fun _ hp => (Finset.mem_filter.1 hp).2)

theorem w887192 {k m d : ℕ} (hk : 1 ≤ k) (hm : m ≠ 0) (hd : Squarefree d)
    (hdk : d ^ k ∣ m) : d ∣ w748693 k m := by
  rw [← Nat.prod_primeFactors_of_squarefree hd]
  refine Finset.prod_dvd_prod_of_subset _ _ _ fun p hp => ?_
  have hpk : p ^ k ∣ m := (pow_dvd_pow_of_dvd (Nat.dvd_of_mem_primeFactors hp) k).trans hdk
  refine Finset.mem_filter.2 ⟨Nat.mem_primeFactors.2 ⟨Nat.prime_of_mem_primeFactors hp, ?_, hm⟩, hpk⟩
  exact (dvd_pow_self p (by omega)).trans hpk

theorem w455398 {k m : ℕ} (hk : 1 ≤ k) (hm : m ≠ 0) :
    w748693 k m = 1 ↔ ∀ p : ℕ, p.Prime → ¬ p ^ k ∣ m := by
  have h := w101777 k m
  constructor
  · intro h1 p hp hpk
    have hmem : p ∈ {p ∈ m.primeFactors | p ^ k ∣ m} :=
      Finset.mem_filter.2 ⟨Nat.mem_primeFactors.2 ⟨hp, (dvd_pow_self p (by omega)).trans hpk, hm⟩, hpk⟩
    rw [← h, h1] at hmem
    simp at hmem
  · intro hno
    have hempty : (w748693 k m).primeFactors = ∅ := by
      rw [h, Finset.filter_eq_empty_iff]
      exact fun p hp => hno p (Nat.prime_of_mem_primeFactors hp)
    rcases Nat.primeFactors_eq_empty.1 hempty with h0 | h1
    · exact absurd h0 (w884189 k m)
    · exact h1

theorem w029365 (n : ℕ) : ∑ d ∈ n.divisors, moebius d = if n = 1 then 1 else 0 := by
  rw [← coe_mul_zeta_apply, moebius_mul_coe_zeta, one_apply]

end w940561

open w940561 ArithmeticFunction in
theorem w229247 : w940561 := by
  intro k n B hk hn hB
  have hm : n.natAbs ≠ 0 := Int.natAbs_ne_zero.2 hn
  have hcast : ∀ d : ℕ, ((d : ℕ) : ℤ) ^ k ∣ n ↔ d ^ k ∣ n.natAbs := fun d => by
    rw [← Int.natCast_dvd]; push_cast; rfl
  have hsub : (w748693 k n.natAbs).divisors ⊆
      {d ∈ Finset.Icc 1 B | ((d : ℕ) : ℤ) ^ k ∣ n} := by
    intro d hd
    have w826431 := Nat.dvd_of_mem_divisors hd
    have hdk : d ^ k ∣ n.natAbs := (pow_dvd_pow_of_dvd w826431 k).trans (w272484 k n.natAbs)
    have w579870 : 0 < d := Nat.pos_of_mem_divisors hd
    have hle : d ≤ n.natAbs :=
      (Nat.le_self_pow (by omega) d).trans (Nat.le_of_dvd (Nat.pos_of_ne_zero hm) hdk)
    exact Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨w579870, hle.trans hB⟩, (hcast d).2 hdk⟩
  have w579418 : ∀ d ∈ {d ∈ Finset.Icc 1 B | ((d : ℕ) : ℤ) ^ k ∣ n},
      d ∉ (w748693 k n.natAbs).divisors → moebius d = 0 := by
    intro d hd hnot
    by_contra hμ
    have hsq := moebius_ne_zero_iff_squarefree.1 hμ
    have hdk := (hcast d).1 (Finset.mem_filter.1 hd).2
    exact hnot (Nat.mem_divisors.2 ⟨w887192 hk hm hsq hdk, w884189 k n.natAbs⟩)
  rw [← Finset.sum_subset hsub w579418, w029365]
  have hiff : w748693 k n.natAbs = 1 ↔ w687730 k n := by
    rw [w455398 hk hm]
    refine ⟨fun h => ⟨hn, fun p hp hpk => h p hp ((hcast p).1 (by exact_mod_cast hpk))⟩,
      fun h p hp hpk => h.2 p hp ?_⟩
    exact_mod_cast (hcast p).2 hpk
  by_cases h : w687730 k n <;> simp [h, hiff]

end w439130.w859866
