module
public import Mathlib

@[expose] public section

namespace w387988.w607049.w782690
open MvPolynomial

theorem w266774 {R S σ τ : Type} [CommRing R] [CommRing S] [Algebra R S] [Fintype σ]
    (p : MvPolynomial σ R) (u : σ → MvPowerSeries τ S) (t : τ) :
    MvPowerSeries.pderiv t (aeval u p) =
      ∑ j, aeval u (MvPolynomial.pderiv j p) * MvPowerSeries.pderiv t (u j) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a =>
    have h : aeval u (C a : MvPolynomial σ R) =
        algebraMap S (MvPowerSeries τ S) (algebraMap R S a) := by
      rw [aeval_C, IsScalarTower.algebraMap_apply R S]
    simp [h]
  | add p q hp hq =>
    simp only [map_add, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p i hp =>
    simp only [map_mul, aeval_X, Derivation.leibniz, hp, MvPolynomial.pderiv_X, smul_eq_mul,
      Finset.mul_sum]
    have hs : ∀ x, aeval u (p * Pi.single (M := fun _ => MvPolynomial σ R) x 1 i +
          X i * MvPolynomial.pderiv x p) * MvPowerSeries.pderiv t (u x) =
        (if x = i then aeval u p * MvPowerSeries.pderiv t (u i) else 0) +
          u i * (aeval u (MvPolynomial.pderiv x p) * MvPowerSeries.pderiv t (u x)) := by
      intro x
      by_cases h : x = i
      · subst h
        simp only [Pi.single_eq_same, map_add, map_mul, map_one, aeval_X, ↓reduceIte]
        ring
      · simp only [Pi.single_eq_of_ne' h, map_add, map_mul, map_zero, aeval_X, h, ↓reduceIte]
        ring
    rw [Finset.sum_congr rfl fun x _ => hs x, Finset.sum_add_distrib, Finset.sum_ite_eq']
    simp

end w387988.w607049.w782690
