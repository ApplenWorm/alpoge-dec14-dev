import P.M61093

noncomputable section
namespace w403962.w180618.w683542
open w439130
open D Polynomial

variable {F : Type} [Field F]

private theorem w617653 (L : Type) [Field L] [Algebra F L] (u v : F) (x y z : L)
    (P : MvPolynomial (Fin 3) F) :
    ((w667821 u v P).map (MvPolynomial.map (algebraMap F L))).eval₂ (MvPolynomial.eval ![x, z]) y =
      MvPolynomial.aeval ![x + algebraMap F L u * y, y, z + algebraMap F L v * y] P := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    simp [w667821, MvPolynomial.algebraMap_eq, Polynomial.algebraMap_apply]
  | add p q hp hq => simp only [map_add, Polynomial.map_add, Polynomial.eval₂_add, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, Polynomial.map_mul, Polynomial.eval₂_mul, hp, MvPolynomial.aeval_X]
    congr 1
    fin_cases i <;> simp [w667821]

theorem w059661 (L : Type) [Field L] [Algebra F L] (G : MvPolynomial (Fin 3) F) (u v : F)
    (x y z : L) :
    v080867 (lift L (w043798 G u v)) x y z = (algebraMap F L (MvPolynomial.eval ![u, 1, v] G))⁻¹ *
      MvPolynomial.aeval ![x + algebraMap F L u * y, y, z + algebraMap F L v * y] G := by
  unfold v080867 lift w043798
  rw [Polynomial.map_mul, Polynomial.eval₂_mul, w617653, Polynomial.map_C,
    Polynomial.eval₂_C, MvPolynomial.map_C, MvPolynomial.eval_C, map_inv₀]

end w403962.w180618.w683542
