module
public import P.M51105

@[expose] public section

namespace w387988.w607049.w782690
open MvPolynomial

theorem w908762 {K κ : Type} [Field K] [CharZero K] (a : κ → K)
    (ha : AlgebraicIndependent ℚ a) (y : K) (H : MvPolynomial (Option κ) ℤ) (hH : H ≠ 0)
    (hy : aeval (fun o : Option κ => o.elim y a) H = 0) :
    ∃ (L : ℕ) (A : Fin (L + 1) → MvPolynomial κ ℤ), L ≤ H.totalDegree ∧
      (∀ j : Fin (L + 1), A j = (optionEquivLeft ℤ κ H).coeff j) ∧
      aeval a (A (Fin.last L)) ≠ 0 ∧ ∑ j, aeval a (A j) * y ^ (j : ℕ) = 0 := by
  set Hp := optionEquivLeft ℤ κ H with hHp
  have w031433 : Hp ≠ 0 := fun h => hH ((optionEquivLeft ℤ κ).injective (by rw [← hHp, h, map_zero]))
  have hrel : ∀ P : MvPolynomial (Option κ) ℤ, aeval (fun o : Option κ => o.elim y a) P =
      (optionEquivLeft ℤ κ P).eval₂ (aeval a : MvPolynomial κ ℤ →ₐ[ℤ] K).toRingHom y := by
    intro P
    induction P using MvPolynomial.induction_on with
    | C r =>
      simp only [aeval_C, optionEquivLeft_C, Polynomial.eval₂_C]
      simp
    | add p q hp hq => simp [hp, hq, Polynomial.eval₂_add]
    | mul_X p n hp =>
      cases n with
      | none => simp [hp, optionEquivLeft_X_none, Polynomial.eval₂_mul]
      | some k => simp [hp, optionEquivLeft_X_some, Polynomial.eval₂_mul]
  have ha' : AlgebraicIndependent ℤ a :=
    ha.restrictScalars (K := ℚ) (RingHom.injective_int (algebraMap ℤ ℚ))
  refine ⟨Hp.natDegree, fun j => Hp.coeff j, ?_, fun j => rfl, ?_, ?_⟩
  · rw [hHp, natDegree_optionEquivLeft]
    exact degreeOf_le_totalDegree H none
  · intro h
    have h' : aeval a Hp.leadingCoeff = 0 := h
    have hlc : Hp.leadingCoeff = 0 := ha' (h'.trans (map_zero _).symm)
    exact w031433 (Polynomial.leadingCoeff_eq_zero.mp hlc)
  · have h1 := (hrel H).symm.trans hy
    rw [Polynomial.eval₂_eq_sum_range] at h1
    rw [← h1]
    exact Fin.sum_univ_eq_sum_range (fun i => (aeval a).toRingHom (Hp.coeff i) * y ^ i) _

end w387988.w607049.w782690
