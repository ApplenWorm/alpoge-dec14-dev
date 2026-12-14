module
public import P.M01450

@[expose] public section

namespace w439130.w859866

namespace w361257

theorem w074162 (m q : ℕ) (hm : m ≠ 0) :
    (w351061.w856042 m).factorization q ≤ 1 ∧ (w351061.w856042 m).factorization q ≤ m.factorization q := by
  have hsum : (w351061.w856042 m).factorization q = ∑ p ∈ m.primeFactors, (p.factorization q) := by
    unfold w351061.w856042
    rw [Nat.factorization_prod (fun p hp => (Nat.prime_of_mem_primeFactors hp).ne_zero),
      Finsupp.finsetSum_apply]
  have w220495 : ∀ p ∈ m.primeFactors, p.factorization q = if p = q then 1 else 0 := by
    intro p hp
    rw [(Nat.prime_of_mem_primeFactors hp).factorization, Finsupp.single_apply]
  rw [hsum, Finset.sum_congr rfl w220495, Finset.sum_ite_eq']
  split_ifs with hq
  · exact ⟨le_rfl, (Nat.prime_of_mem_primeFactors hq).factorization_pos_of_dvd hm
      (Nat.dvd_of_mem_primeFactors hq)⟩
  · exact ⟨zero_le_one, Nat.zero_le _⟩

theorem w616476 {J : ℕ} (p : Fin J → ℕ) (hp : ∀ i, (p i).Prime) (q : ℕ) :
    (∏ i, p i).factorization q = ∑ i, if p i = q then 1 else 0 := by
  rw [Nat.factorization_prod (fun i _ => (hp i).ne_zero), Finsupp.finsetSum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [(hp i).factorization, Finsupp.single_apply]

theorem w523455 {J : ℕ} (y : Fin J → ℕ) (p : Fin J → ℕ) (hp : ∀ i, (p i).Prime) (hy : ∀ i, y i ≠ 0)
    (hdvd : ∀ i, p i ^ 2 ∣ y i) (q : ℕ) :
    2 * ∑ i, (if p i = q then 1 else 0) ≤ (∏ i, y i).factorization q := by
  rw [Nat.factorization_prod (fun i _ => hy i), Finsupp.finsetSum_apply, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  split_ifs with h
  · rw [mul_one]
    exact ((hp i).pow_dvd_iff_le_factorization (hy i)).1 (hdvd i) |>.trans_eq (by rw [h])
  · exact Nat.zero_le _

theorem w172200 {J : ℕ} (y : Fin J → ℕ) (p : Fin J → ℕ) (hp : ∀ i, (p i).Prime)
    (hy : ∀ i, y i ≠ 0) (hdvd : ∀ i, p i ^ 2 ∣ y i) :
    w351061.w856042 (∏ i, y i) * ∏ i, p i ∣ ∏ i, y i := by
  have hN : ∏ i, y i ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => hy i
  have hR : w351061.w856042 (∏ i, y i) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun q hq => (Nat.prime_of_mem_primeFactors hq).ne_zero
  have hP : ∏ i, p i ≠ 0 := Finset.prod_ne_zero_iff.2 fun i _ => (hp i).ne_zero
  refine (Nat.factorization_le_iff_dvd (mul_ne_zero hR hP) hN).1 fun q => ?_
  rw [Nat.factorization_mul hR hP, Finsupp.add_apply, w616476 p hp q]
  have h1 := w074162 (∏ i, y i) q hN
  have h2 := w523455 y p hp hy hdvd q
  omega

end w361257

open w361257 in
theorem w721086 : w361257 := by
  intro J x p hp hx hdvd
  have habs : (∏ i, x i).natAbs = ∏ i, (x i).natAbs := map_prod Int.natAbsHom x Finset.univ
  rw [habs]
  have hy : ∀ i, (x i).natAbs ≠ 0 := fun i => Int.natAbs_ne_zero.2 (hx i)
  have hd : ∀ i, p i ^ 2 ∣ (x i).natAbs := fun i => by
    have := Int.natAbs_dvd_natAbs.2 (hdvd i)
    simpa [Int.natAbs_pow] using this
  exact Nat.le_of_dvd (Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ => hy i))
    (w172200 _ p hp hy hd)

end w439130.w859866
