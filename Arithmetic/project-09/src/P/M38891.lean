module
public import P.M43313

public section

noncomputable section

namespace w439130.w408040.w064542

open MvPolynomial

theorem w242887 {K : Type} [Field K] {n : ℕ} (G H : Matrix (Fin n) (Fin n) K) (i : Fin n) :
    subst H (∑ j, C (G i j) * X j) = ∑ k, C ((G * H) i k) * X k := by
  simp only [subst, map_sum, map_mul, aeval_C, aeval_X, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul,
    mul_assoc]
  exact Finset.sum_comm

theorem v958932 {K : Type} [Field K] {n : ℕ} (G H : Matrix (Fin n) (Fin n) K) (q : MvPolynomial (Fin n) K) :
    subst (G * H) q = subst H (subst G q) := by
  change _ = (aeval fun i => ∑ j, C (H i j) * X j) (aeval (fun i => ∑ j, C (G i j) * X j) q)
  rw [← AlgHom.comp_apply, comp_aeval]
  exact congrArg (fun f => aeval f q) (funext fun i => (w242887 G H i).symm)

theorem w543812 : w418265 := by
  intro K _ n N G H
  refine LinearMap.ext fun q => Subtype.ext ?_
  exact v958932 G H q

end w439130.w408040.w064542
