module
public import P.M04309

@[expose] public section

namespace w439130.v447140

theorem w915921 (a₀ y m : ℤ) (hm : m ≠ 0) : w375659 a₀ y m ∣ m.natAbs := by
  unfold w375659
  exact (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _)).trans
    (dvd_of_eq (Nat.prod_primeFactors_pow_factorization (Int.natAbs_ne_zero.2 hm)).symm)

theorem w885641 (a₀ y m : ℤ) : Nat.Coprime (w375659 a₀ y m) (w348110 a₀ y m) := by
  unfold w375659
  refine Nat.Coprime.prod_left fun l hl => Nat.Coprime.pow_left _ ?_
  rw [Finset.mem_filter] at hl
  exact (Nat.Prime.coprime_iff_not_dvd (Nat.prime_of_mem_primeFactors hl.1)).2 hl.2

theorem w727916 : w019573 := by
  intro _ r a₀ y m _ hm
  have h0 : m.natAbs ≠ 0 := Int.natAbs_ne_zero.2 hm
  have hsub : (w375659 a₀ y m).primeFactors ⊆ m.natAbs.primeFactors :=
    Nat.primeFactors_mono (w915921 a₀ y m hm) h0
  refine ⟨fun e => ?_, fun e e' w713276 => ?_, fun e => ?_⟩
  · unfold w351046
    rw [← Finset.prod_pow]
    refine (Finset.prod_dvd_prod_of_dvd _ (fun l => l ^ m.natAbs.factorization l) fun l hl => ?_).trans ?_
    · rw [Finset.mem_filter] at hl
      rw [← pow_mul, ← hl.2]
      exact pow_dvd_pow l (Nat.mul_div_le (m.natAbs.factorization l) (w870789 r (m.natAbs.factorization l)))
    · exact (Finset.prod_dvd_prod_of_subset _ _ _ ((Finset.filter_subset _ _).trans hsub)).trans
        (dvd_of_eq (Nat.prod_primeFactors_pow_factorization h0).symm)
  · unfold w351046
    refine Nat.Coprime.prod_left fun l hl => Nat.Coprime.prod_right fun l' hl' => ?_
    rw [Finset.mem_filter] at hl hl'
    refine Nat.Coprime.pow _ _ ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hl.1)
      (Nat.prime_of_mem_primeFactors hl'.1)).2 ?_)
    rintro rfl
    exact w713276 (hl.2.symm.trans hl'.2)
  · unfold w351046
    refine Nat.Coprime.prod_left fun l hl => Nat.Coprime.pow_left _ ?_
    rw [Finset.mem_filter] at hl
    exact Nat.Coprime.coprime_dvd_left (Nat.dvd_of_mem_primeFactors hl.1) (w885641 a₀ y m)

end w439130.v447140
