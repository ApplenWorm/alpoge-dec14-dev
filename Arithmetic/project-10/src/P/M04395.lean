module

public import P.M58766

@[expose] public section

namespace w387988.w007212

open w387988.w304991

private theorem w221143 (A B : ℤ) :
    v579723 (w923474 A B) = ∏ᶠ p : Nat.Primes, (p : ℕ) ^ w943603 p A B :=
  finprod_congr fun p ↦ by simp [w943603, p.2]

private theorem w813365 {p : ℕ} (hp : p.Prime) :
    p = 2 ∨ p = 3 ∨ 5 ≤ p := by
  have h2 := hp.two_le
  have h4 : p ≠ 4 := by rintro rfl; norm_num at hp
  omega

theorem w918552 : w962305 := by
  intro w123776 A B w418967 hD
  have w763468 : ∀ p : ℕ, p.Prime → 5 ≤ p → w943603 p A B = w059455 p A B :=
    fun p hp h5 ↦ w123776 p hp h5 A B (w418967 p hp) hD
  have hD' : (w160820 A B).natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hD
  set T : Finset ℕ := {p ∈ (w160820 A B).natAbs.primeFactors | 5 ≤ p} with hT
  have hprime : ∀ p ∈ insert 2 (insert 3 T), p.Prime := by
    simp only [Finset.mem_insert, hT, Finset.mem_filter, Nat.mem_primeFactors]
    rintro p (rfl | rfl | ⟨⟨hp, -⟩, -⟩)
    exacts [Nat.prime_two, Nat.prime_three, hp]
  have hsupp :
      Function.mulSupport (fun p : {p : ℕ // p.Prime} ↦ (p : ℕ) ^ w943603 p A B) ⊆
      ((insert 2 (insert 3 T)).subtype Nat.Prime : Set {p : ℕ // p.Prime}) := by
    intro p hp
    simp only [Finset.mem_coe, Finset.mem_subtype, Finset.mem_insert, hT, Finset.mem_filter,
      Nat.mem_primeFactors]
    rcases w813365 p.2 with h | h | h5
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    refine Or.inr (Or.inr ⟨⟨p.2, ?_, hD'⟩, h5⟩)
    by_contra hdvd
    refine hp ?_
    dsimp only
    simp [w763468 p p.2 h5, w059455, show ¬ (p : ℕ) < 5 by omega, Int.natCast_dvd, hdvd]
  have w791868 : (2 : ℕ) ∉ insert 3 T := by simp [hT]
  have w369358 : (3 : ℕ) ∉ T := by simp [hT]
  rw [w221143]
  change ∏ᶠ p : {p : ℕ // p.Prime}, (p : ℕ) ^ w943603 p A B = _
  rw [finprod_eq_prod_of_mulSupport_subset _ hsupp,
    Finset.prod_subtype_eq_prod_filter (fun n : ℕ ↦ n ^ w943603 n A B),
    Finset.filter_true_of_mem hprime,
    Finset.prod_insert w791868, Finset.prod_insert w369358, w481203, w825106,
    ← hT, mul_assoc]
  congr 2
  refine Finset.prod_congr rfl fun p hp ↦ ?_
  simp only [hT, Finset.mem_filter, Nat.mem_primeFactors] at hp
  obtain ⟨⟨hp, hdvd, -⟩, h5⟩ := hp
  split_ifs with hA <;>
    simp [w763468 p hp h5, w059455, show ¬ p < 5 by omega, Int.natCast_dvd, hdvd, hA]

end w387988.w007212
