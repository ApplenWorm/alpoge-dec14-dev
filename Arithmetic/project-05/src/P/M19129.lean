module
public import P.M00949
public import P.M74561

@[expose] public section

noncomputable section
namespace w439130.w859866.w451509
open Polynomial

namespace w549642

theorem w608554 (n k : ℕ) (hn : n ≠ 0) : ∏ p ∈ n.primeFactors, p ^ k ≤ n ^ k := by
  rw [Finset.prod_pow]
  exact Nat.pow_le_pow_left (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) (Nat.prod_primeFactors_dvd n)) k

end w549642

open w469114 w549642 in
theorem w955875 (hM : w146379) (hB : w211488) (hP : w019064)
    (hL : w931556) : w549642 := by
  classical
  intro f H k hsep w795580 hH hk d hd
  obtain ⟨u, w, D, hD, w348618, w358853⟩ := hB f hsep w795580 H hH
  have hf : f ≠ 0 := by
    rintro rfl
    simp at w795580
  set E : ℤ := D * f.leadingCoeff with w903910
  have hE : E ≠ 0 := mul_ne_zero hD (leadingCoeff_ne_zero.mpr hf)
  set P := E.natAbs.primeFactors with w481624
  have w525367 : E.natAbs ≤ w786390 f.natDegree H * H := by
    have h1 : (D.natAbs : ℤ) ≤ w786390 f.natDegree H := by rwa [Int.natCast_natAbs]
    have h2 : (f.leadingCoeff.natAbs : ℤ) ≤ H := by
      rw [Int.natCast_natAbs]
      exact hH _
    rw [w903910, Int.natAbs_mul]
    exact Nat.mul_le_mul (by exact_mod_cast h1) (by exact_mod_cast h2)
  have w704251 : ∏ p ∈ P, p ^ k ≤ w405118 f.natDegree H k :=
    (w608554 _ k (Int.natAbs_ne_zero.mpr hE)).trans (Nat.pow_le_pow_left w525367 k)
  have hprime : ∀ p ∈ d.primeFactors, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors hp
  have hdk : d ^ k = ∏ p ∈ d.primeFactors, p ^ k := by
    rw [Finset.prod_pow, Nat.prod_primeFactors_of_squarefree hd]
  have hloc : ∀ p ∈ d.primeFactors,
      w576438 f (p ^ k) ≤ (if p ∈ P then p ^ k else 1) * f.natDegree := by
    intro p hp
    have hpp := hprime p hp
    split_ifs with w772245
    · exact (w710594 f _).trans (Nat.le_mul_of_pos_right _ w795580)
    · have w425667 : ¬ (p : ℤ) ∣ E := by
        intro h
        exact w772245 (Nat.mem_primeFactors.mpr ⟨hpp, Int.natCast_dvd.mp h, Int.natAbs_ne_zero.mpr hE⟩)
      have w446003 : ¬ (p : ℤ) ∣ D := fun h => w425667 (h.mul_right _)
      have hnl : ¬ (p : ℤ) ∣ f.leadingCoeff := fun h => w425667 (h.mul_left _)
      rw [one_mul]
      exact (hL f u w D w358853 p hpp w446003 k hk).trans (hP f p hpp hnl)
  have hsub : (d.primeFactors.filter (· ∈ P)) ⊆ P := fun _ hx => (Finset.mem_filter.mp hx).2
  have hC : ∏ p ∈ d.primeFactors.filter (· ∈ P), p ^ k ≤ ∏ p ∈ P, p ^ k := by
    refine Nat.le_of_dvd ?_ (Finset.prod_dvd_prod_of_subset _ _ _ hsub)
    exact Finset.prod_pos fun p hp => pow_pos (Nat.prime_of_mem_primeFactors hp).pos k
  calc w576438 f (d ^ k) = ∏ p ∈ d.primeFactors, w576438 f (p ^ k) := by
        rw [hdk, w946337 hM f k _ hprime]
    _ ≤ ∏ p ∈ d.primeFactors, (if p ∈ P then p ^ k else 1) * f.natDegree :=
        Finset.prod_le_prod hloc
    _ = (∏ p ∈ d.primeFactors.filter (· ∈ P), p ^ k) * f.natDegree ^ d.primeFactors.card := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_filter]
    _ ≤ w405118 f.natDegree H k * f.natDegree ^ d.primeFactors.card :=
        Nat.mul_le_mul_right _ (hC.trans w704251)

end w439130.w859866.w451509
