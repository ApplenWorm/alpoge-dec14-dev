module
public import P.M76318

@[expose] public section

namespace w387988.w703637

open Finset

private lemma w663916 {n : ℕ} {P : MvPolynomial (Fin n) ℤ} {u : Fin n →₀ ℕ}
    (hu : u ∈ P.support) (i : Fin n) : u i ≤ P.totalDegree := by
  classical
  refine le_trans ?_ (MvPolynomial.le_totalDegree hu)
  by_cases h : i ∈ u.support
  · exact Finset.single_le_sum (f := fun j => u j) (fun _ _ => Nat.zero_le _) h
  · simp [Finsupp.notMem_support_iff.mp h]

private lemma w797177 {n e : ℕ} {P : MvPolynomial (Fin n) ℤ} (hP : P.totalDegree ≤ e) :
    #P.support ≤ (e + 1) ^ n := by
  classical
  have key : #P.support ≤ #(Fintype.piFinset fun _ : Fin n => range (e + 1)) := by
    refine Finset.card_le_card_of_injOn (fun u i => u i) ?_ ?_
    · intro u hu
      rw [Finset.mem_coe, Fintype.mem_piFinset]
      exact fun i => mem_range.2 (Nat.lt_succ_of_le ((w663916 hu i).trans hP))
    · intro u _ v _ huv
      exact DFunLike.coe_injective huv
  simpa [Fintype.card_piFinset] using key

private lemma w812242 {n : ℕ} (P : MvPolynomial (Fin n) ℤ)
    (s : Fin n →₀ ℕ) :
    #((antidiagonal s).filter fun x => x.1 ∈ P.support) ≤ #P.support := by
  classical
  refine Finset.card_le_card_of_injOn Prod.fst ?_ ?_
  · intro x hx
    exact (mem_filter.1 hx).2
  · intro x hx y hy hxy
    have hx' := mem_antidiagonal.1 (mem_filter.1 hx).1
    have hy' := mem_antidiagonal.1 (mem_filter.1 hy).1
    have h2 : x.2 = y.2 := by
      have : x.1 + x.2 = x.1 + y.2 := by rw [hx', hxy, hy']
      exact add_left_cancel this
    exact Prod.ext hxy h2

theorem w220940 : w063681 := by
  classical
  intro n P Q e₁ e₂ H₁ H₂ hP hQ
  refine ⟨(MvPolynomial.totalDegree_mul P Q).trans (Nat.add_le_add hP.1 hQ.1), fun s => ?_⟩
  rw [MvPolynomial.coeff_mul]
  have hcard : (#((antidiagonal s).filter fun x => x.1 ∈ P.support) : ℤ) ≤ ((e₁ + 1) ^ n : ℕ) :=
    by exact_mod_cast (w812242 P s).trans (w797177 hP.1)
  calc |∑ x ∈ antidiagonal s, P.coeff x.1 * Q.coeff x.2|
      ≤ ∑ x ∈ antidiagonal s, |P.coeff x.1 * Q.coeff x.2| := abs_sum_le_sum_abs _ _
    _ = ∑ x ∈ (antidiagonal s).filter (fun x => x.1 ∈ P.support),
          |P.coeff x.1 * Q.coeff x.2| := by
        refine (sum_filter_of_ne ?_).symm
        intro x _ hx
        by_contra h
        rw [MvPolynomial.notMem_support_iff.1 h] at hx
        simp at hx
    _ ≤ ∑ x ∈ (antidiagonal s).filter (fun x => x.1 ∈ P.support), ((H₁ : ℤ) * H₂) := by
        gcongr with x hx
        rw [abs_mul]
        exact mul_le_mul (hP.2 _) (hQ.2 _) (abs_nonneg _) (Int.natCast_nonneg _)
    _ = (#((antidiagonal s).filter fun x => x.1 ∈ P.support) : ℤ) * ((H₁ : ℤ) * H₂) := by
        rw [sum_const, nsmul_eq_mul]
    _ ≤ (((e₁ + 1) ^ n : ℕ) : ℤ) * ((H₁ : ℤ) * H₂) := by
        gcongr
    _ = (((e₁ + 1) ^ n * H₁ * H₂ : ℕ) : ℤ) := by
        push_cast; ring

end w387988.w703637
