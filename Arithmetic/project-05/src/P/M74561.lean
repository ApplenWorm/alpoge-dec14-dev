module
public import P.M28414

@[expose] public section

noncomputable section
namespace w439130.w859866
open Polynomial

namespace w469114

theorem w937103 (f : ℤ[X]) : w576438 f 1 = 1 := by
  simp [w576438]

theorem w710594 (f : ℤ[X]) (n : ℕ) : w576438 f n ≤ n := by
  unfold w576438
  exact (Finset.card_filter_le _ _).trans (Finset.card_range n).le

theorem w946337 (hM : w146379) (f : ℤ[X]) (k : ℕ) (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime) :
    w576438 f (∏ p ∈ S, p ^ k) = ∏ p ∈ S, w576438 f (p ^ k) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [w937103]
  | insert a S ha ih =>
    have hpa : a.Prime := hS a (Finset.mem_insert_self a S)
    have hS' : ∀ p ∈ S, p.Prime := fun p hp => hS p (Finset.mem_insert_of_mem hp)
    have hcop : Nat.Coprime (a ^ k) (∏ p ∈ S, p ^ k) := by
      refine Nat.Coprime.prod_right fun p hp => Nat.Coprime.pow k k ?_
      exact (Nat.coprime_primes hpa (hS' p hp)).mpr fun h => ha (h ▸ hp)
    rw [Finset.prod_insert ha, Finset.prod_insert ha, hM f _ _ hcop, ih hS']

end w469114

open w469114 in
theorem w198845 (hM : w146379) (hB : w115496) (hP : w019064)
    (hL : w931556) : w469114 := by
  classical
  intro f k hsep w795580 hk
  obtain ⟨u, w, D, hD, w358853⟩ := hB f hsep
  have hf : f ≠ 0 := by
    rintro rfl
    simp at w795580
  set E : ℤ := D * f.leadingCoeff with w903910
  have hE : E ≠ 0 := mul_ne_zero hD (leadingCoeff_ne_zero.mpr hf)
  set P := E.natAbs.primeFactors with w481624
  refine ⟨∏ p ∈ P, p ^ k, fun d hd => ?_⟩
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
    _ ≤ (∏ p ∈ P, p ^ k) * f.natDegree ^ d.primeFactors.card := Nat.mul_le_mul_right _ hC

end w439130.w859866
