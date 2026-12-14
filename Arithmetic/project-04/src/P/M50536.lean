import Mathlib

noncomputable section

namespace w439130.w772194.w438592.w925543.w839052

theorem w079593 {N : ℕ} (p : MvPolynomial (Fin N) ℂ) {φ : ℂ → Fin N → ℂ} {u : Fin N → ℂ} {s : ℂ}
    (h : HasDerivAt φ u s) :
    HasDerivAt (fun t => MvPolynomial.eval (φ t) p)
      (∑ i, MvPolynomial.eval (φ s) (MvPolynomial.pderiv i p) * u i) s := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a => simpa using hasDerivAt_const s a
  | add p q hp hq =>
    have := hp.add hq
    simp only [map_add, add_mul, Finset.sum_add_distrib]
    exact this
  | mul_X p j hp =>
    have hj : HasDerivAt (fun t => φ t j) (u j) s := hasDerivAt_pi.1 h j
    convert hp.mul hj using 1
    · ext t; simp
    · simp only [map_mul, Derivation.leibniz, MvPolynomial.pderiv_X, smul_eq_mul, map_add,
        MvPolynomial.eval_X, add_mul, Finset.sum_add_distrib, Finset.sum_mul]
      rw [add_comm]
      congr 1
      · refine Finset.sum_congr rfl fun i _ => ?_
        ring
      · rw [Finset.sum_eq_single j]
        · simp
        · intro b _ hb; simp [hb]
        · simp

end w439130.w772194.w438592.w925543.w839052
