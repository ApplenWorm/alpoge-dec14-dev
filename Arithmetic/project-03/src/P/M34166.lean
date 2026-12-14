module
public import P.M10391

@[expose] public section

noncomputable section
namespace w439130.v447140
open MvPolynomial

def w612610 (F : MvPolynomial (Fin 2) ℤ) : Polynomial ℤ :=
  ∑ m ∈ F.support, Polynomial.C (F.coeff m) * Polynomial.X ^ (m 0)

theorem w665223 (F : MvPolynomial (Fin 2) ℤ) (t : ℤ) :
    (w612610 F).eval t = w206100 F t 1 := by
  unfold w612610 w206100
  rw [MvPolynomial.eval_eq', Polynomial.eval_finset_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  simp [Fin.prod_univ_two]

theorem w734854 {d : ℕ} {F : MvPolynomial (Fin 2) ℤ} (hF : F.IsHomogeneous d)
    {m : Fin 2 →₀ ℕ} (hm : m ∈ F.support) : m 0 + m 1 = d := by
  have h := hF (mem_support_iff.mp hm)
  rw [← h, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
  simp [Fin.sum_univ_two]

theorem w172585 {d : ℕ} {F : MvPolynomial (Fin 2) ℤ} (hF : F.IsHomogeneous d) :
    (w612610 F).natDegree ≤ d := by
  unfold w612610
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm => ?_
  have := w734854 hF hm
  exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by omega)

theorem w261434 {d : ℕ} {F : MvPolynomial (Fin 2) ℤ} (hF : F.IsHomogeneous d)
    {m : Fin 2 →₀ ℕ} (hm : m ∈ F.support) : (w612610 F).coeff (m 0) = F.coeff m := by
  unfold w612610
  rw [Polynomial.finset_sum_coeff, Finset.sum_eq_single m]
  · simp
  · intro m' hm' w713276
    rw [Polynomial.coeff_C_mul_X_pow]
    split_ifs with h
    · exfalso
      apply w713276
      have h1 := w734854 hF hm
      have h2 := w734854 hF hm'
      ext i
      fin_cases i
      · exact h.symm
      · simp only [Fin.mk_one, Fin.isValue]
        omega
    · rfl
  · intro h
    exact absurd hm h

theorem w335041 {d : ℕ} {F : MvPolynomial (Fin 2) ℤ} (hF : F.IsHomogeneous d)
    (h0 : F ≠ 0) : w612610 F ≠ 0 := by
  obtain ⟨m, hm⟩ := MvPolynomial.ne_zero_iff.mp h0
  have hm' : m ∈ F.support := mem_support_iff.mpr hm
  intro hp
  have := w261434 hF hm'
  rw [hp, Polynomial.coeff_zero] at this
  exact hm this.symm

theorem w043097 {d : ℕ} {F : MvPolynomial (Fin 2) ℤ} (hF : w000119 d F) :
    ∃ j : ℕ, 1 ≤ j ∧ j ≤ d + 1 ∧ w206100 F (-(j : ℤ)) 1 ≠ 0 := by
  have h0 : F ≠ 0 := by
    rintro rfl
    have h2 := hF.2
    rw [map_zero] at h2
    exact not_squarefree_zero h2
  by_contra w264725
  push_neg at w264725
  apply w335041 hF.1 h0
  refine Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero (w612610 F)
    (f := fun i : Fin (d + 1) => -((i : ℕ) + 1 : ℤ)) ?_ ?_ ?_
  · intro a b hab
    simp only [neg_inj] at hab
    exact Fin.ext (by exact_mod_cast (add_right_cancel hab))
  · intro i
    rw [w665223]
    have := w264725 ((i : ℕ) + 1) (by omega) (by omega)
    simpa using this
  · simpa using Nat.lt_succ_of_le (w172585 hF.1)

end w439130.v447140
