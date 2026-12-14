module
public import P.M46566

@[expose] public section

namespace w439130.w409989.w451509

namespace w789812

theorem w105161 {p A N : ℕ} (hp : p.Prime) {x : ℤ} (hx : x = (A : ℤ) ^ N ∨ x = -(A : ℤ) ^ N)
    (h : (p : ℤ) ∣ x) : p ∣ A := by
  have h' : (p : ℤ) ∣ ((A ^ N : ℕ) : ℤ) := by
    rcases hx with rfl | rfl
    · simpa using h
    · simpa using h
  exact hp.dvd_of_dvd_pow (Int.natCast_dvd_natCast.mp h')

end w789812

open w789812 in
theorem w848842 : w789812 := by
  intro N A B A' B' hcop
  set v : Fin 4 → ℤ := ![(A : ℤ) ^ N, (B : ℤ) ^ N, -(A' : ℤ) ^ N, -(B' : ℤ) ^ N] with w573381
  set g := Finset.univ.gcd v with hg
  have w201631 : 0 ≤ g := Int.nonneg_of_normalize_eq_self (Finset.normalize_gcd)
  have hdvd : ∀ i, g ∣ v i := fun i => Finset.gcd_dvd (Finset.mem_univ i)
  have habs : g.natAbs = 1 := by
    refine Nat.eq_one_iff_not_exists_prime_dvd.mpr fun p hp hpg => hp.one_lt.ne' ?_
    have w678886 : (p : ℤ) ∣ g := Int.natCast_dvd.mpr hpg
    have key : ∀ i, (p : ℤ) ∣ v i := fun i => w678886.trans (hdvd i)
    exact hcop p (w105161 hp (Or.inl rfl) (key 0)) (w105161 hp (Or.inl rfl) (key 1))
      (w105161 hp (Or.inr rfl) (key 2)) (w105161 hp (Or.inr rfl) (key 3))
  omega

end w439130.w409989.w451509
