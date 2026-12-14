module
public import P.M06618

@[expose] public section

noncomputable section
namespace w439130.w859866
open Polynomial NumberField

namespace w954789

theorem w645898 (p : MvPolynomial (Fin 2) ℚ) :
    (MvPolynomial.aeval ![(Polynomial.X : ℚ[X]), 1] p).natDegree ≤ p.totalDegree := by
  conv_lhs => rw [p.as_sum]
  rw [map_sum]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm => ?_
  have w795580 := MvPolynomial.le_totalDegree hm
  rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two] at w795580
  rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_pow, mul_one,
    Polynomial.algebraMap_eq]
  exact (Polynomial.natDegree_C_mul_le _ _).trans (by rw [Polynomial.natDegree_X_pow]; omega)

theorem w099165 (g : ℤ[X]) :
    MvPolynomial.map (algebraMap (𝓞 ℚ) ℚ) (w023032 g) =
      MvPolynomial.X 1 * ∑ i ∈ Finset.range (g.natDegree + 1),
        MvPolynomial.C ((g.coeff i : ℤ) : ℚ) * MvPolynomial.X 0 ^ i * MvPolynomial.X 1 ^ (g.natDegree - i) := by
  simp [w023032, map_sum, map_mul, map_pow, MvPolynomial.map_X, map_intCast]

theorem w688628 (g : ℤ[X]) :
    MvPolynomial.aeval ![(Polynomial.X : ℚ[X]), 1] (MvPolynomial.map (algebraMap (𝓞 ℚ) ℚ) (w023032 g)) =
      g.map (Int.castRingHom ℚ) := by
  rw [w099165]
  conv_rhs => rw [Polynomial.as_sum_range_C_mul_X_pow (g.map (Int.castRingHom ℚ)),
    Polynomial.natDegree_map_eq_of_injective (RingHom.injective_int _)]
  simp [map_sum, Polynomial.coeff_map]

theorem w675581 (g : ℤ[X]) :
    (MvPolynomial.map (algebraMap (𝓞 ℚ) ℚ) (w023032 g)).totalDegree ≤ g.natDegree + 1 := by
  rw [w099165]
  refine (MvPolynomial.IsHomogeneous.totalDegree_le (n := 1 + g.natDegree) ?_).trans (by omega)
  refine (MvPolynomial.isHomogeneous_X ℚ 1).mul (MvPolynomial.IsHomogeneous.sum _ _ _ fun i hi => ?_)
  have hi' : i ≤ g.natDegree := by have := Finset.mem_range.mp hi; omega
  have h := ((MvPolynomial.isHomogeneous_X_pow (R := ℚ) (0 : Fin 2) i).mul
    (MvPolynomial.isHomogeneous_X_pow (R := ℚ) (1 : Fin 2) (g.natDegree - i))).C_mul ((g.coeff i : ℤ) : ℚ)
  rw [Nat.add_sub_cancel' hi'] at h
  simpa [mul_assoc] using h

end w954789

open w954789 in
theorem w647275 : w954789 := by
  intro g hg hsep y ⟨z, hz⟩
  set Φ := MvPolynomial.map (algebraMap (𝓞 ℚ) ℚ) (w023032 g) with hΦ
  set ψ := MvPolynomial.aeval (R := ℚ) ![(Polynomial.X : ℚ[X]), 1] with hψ
  have hf : ψ Φ = g.map (Int.castRingHom ℚ) := w688628 g
  have w547617 : (g.map (Int.castRingHom ℚ)).natDegree = g.natDegree :=
    Polynomial.natDegree_map_eq_of_injective (RingHom.injective_int _) g
  have w029106 : g.map (Int.castRingHom ℚ) ≠ 0 := by
    intro h; rw [h, Polynomial.natDegree_zero] at w547617; omega
  have w120671 : Φ ≠ 0 := by intro h; rw [h, map_zero] at hf; exact w029106 hf.symm
  have hy0 : y ≠ 0 := by rintro rfl; simp at hz; exact w120671 hz
  have w333658 : z ≠ 0 := by rintro rfl; simp at hz; exact w120671 hz
  have w102701 : ψ y * ψ y * ψ z = g.map (Int.castRingHom ℚ) := by rw [← hf, hz, map_mul, map_mul]
  have hunit : IsUnit (ψ y) := hsep.squarefree (ψ y) ⟨ψ z, w102701.symm⟩
  have hdy : (ψ y).natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hunit
  have hn : g.natDegree ≤ z.totalDegree := by
    calc g.natDegree = (ψ y * ψ y * ψ z).natDegree := by rw [w102701, w547617]
      _ ≤ (ψ y * ψ y).natDegree + (ψ z).natDegree := Polynomial.natDegree_mul_le
      _ ≤ (ψ y).natDegree + (ψ y).natDegree + (ψ z).natDegree := by
          gcongr; exact Polynomial.natDegree_mul_le
      _ ≤ z.totalDegree := by rw [hdy]; simpa using w645898 z
  have w446516 : y.totalDegree + y.totalDegree + z.totalDegree ≤ g.natDegree + 1 := by
    rw [← MvPolynomial.totalDegree_mul_of_isDomain hy0 hy0,
      ← MvPolynomial.totalDegree_mul_of_isDomain (mul_ne_zero hy0 hy0) w333658, ← hz]
    exact w675581 g
  have w722735 : y.totalDegree = 0 := by omega
  rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C] at w722735
  rw [w722735] at hy0 ⊢
  exact (isUnit_iff_ne_zero.mpr fun h => hy0 (by rw [h, map_zero])).map MvPolynomial.C

end w439130.w859866
