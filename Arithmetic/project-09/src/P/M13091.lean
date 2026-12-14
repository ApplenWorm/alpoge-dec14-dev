import Mathlib

open MeasureTheory Metric Set MvPolynomial
open scoped ContDiff

namespace w439130.w772194.w187975.w907629

variable {d : ℕ}

private theorem w538091 (P : MvPolynomial (Fin d) ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (fun x : EuclideanSpace ℝ (Fin d) => eval (fun i => x i) P)
      (∑ i, eval (fun i => y i) (pderiv i P) • (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)) y := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa using hasFDerivAt_const a y
  | add p q hp hq =>
    convert hp.add hq using 1
    · ext x; simp
    · simp [map_add, Finset.sum_add_distrib, add_smul]
  | mul_X p i hp =>
    have hi : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin d) => x i) (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) y :=
      by
      convert (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).hasFDerivAt using 1
      funext x; rfl
    convert hp.mul hi using 1
    · ext x; simp
    · ext v
      simp [Derivation.leibniz, pderiv_X, Pi.single_apply, apply_ite, add_mul, ite_mul, Finset.sum_add_distrib, Finset.mul_sum, mul_assoc]

theorem w612280 (P : MvPolynomial (Fin d) ℝ) :
    ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin d) => eval (fun i => x i) P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa using contDiff_const
  | add p q hp hq => simpa [map_add] using hp.add hq
  | mul_X p i hp => simpa [map_mul] using hp.mul (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).contDiff

theorem w200047 (P : MvPolynomial (Fin d) ℝ) :
    fderiv ℝ (fun x : EuclideanSpace ℝ (Fin d) => eval (fun i => x i) P) =
      fun y => ∑ i, eval (fun i => y i) (pderiv i P) • (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) :=
  funext fun y => (w538091 P y).fderiv

theorem w098848 (P : MvPolynomial (Fin d) ℝ) (y v : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (fun x : EuclideanSpace ℝ (Fin d) => eval (fun i => x i) P) y v = ∑ i, v i * eval (fun i => y i) (pderiv i P) := by
  rw [w200047]; simp [mul_comm]

theorem w389972 (P : MvPolynomial (Fin d) ℝ) (y : EuclideanSpace ℝ (Fin d)) :
    ∑ j, fderiv ℝ (fderiv ℝ (fun x : EuclideanSpace ℝ (Fin d) => eval (fun i => x i) P)) y
      (EuclideanSpace.single j 1) (EuclideanSpace.single j 1) =
      eval (fun i => y i) (∑ j, pderiv j (pderiv j P)) := by
  have h2 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) => ∑ i, eval (fun i => y i) (pderiv i P) • (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ))
      (∑ i, (∑ k, eval (fun i => y i) (pderiv k (pderiv i P)) • (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)).smulRight
        (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ)) y :=
    HasFDerivAt.fun_sum fun i _ => (w538091 (pderiv i P) y).smul_const _
  rw [w200047, h2.fderiv]
  simp [map_sum]

end w439130.w772194.w187975.w907629
