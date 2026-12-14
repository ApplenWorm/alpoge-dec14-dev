import P.M35447

namespace w439130.w902588.w647378.w287671

open PowerSeries Finset

variable {R : Type} [CommRing R] [Algebra ℚ R]

noncomputable def v394681 (T : R →+ R) (f : R) : PowerSeries R :=
  PowerSeries.mk fun n => ((n.factorial : ℚ)⁻¹) • T^[n] f

theorem w161132 (T : R →+ R) (f : R) (n : ℕ) :
    coeff n (v394681 T f) = ((n.factorial : ℚ)⁻¹) • T^[n] f :=
  coeff_mk _ _

theorem w928677 (T : R →+ R) (f : R) : constantCoeff (v394681 T f) = f := by
  rw [← coeff_zero_eq_constantCoeff_apply, w161132]
  simp

omit [Algebra ℚ R] in
theorem v349721 (A T : R →+ R) (h : ∀ f g, T (f * g) = A f * g + f * T g) (n : ℕ) (f g : R) :
    T^[n] (f * g) = ∑ p ∈ antidiagonal n, n.choose p.1 • (A^[p.1] f * T^[p.2] g) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, map_sum, sum_antidiagonal_choose_succ_nsmul
      (fun i j => A^[i] f * T^[j] g)]
    simp only [map_nsmul, h, Function.iterate_succ_apply', smul_add, sum_add_distrib]
    rw [add_comm]
    congr 1
    refine sum_congr rfl fun p hp => ?_
    rw [Nat.choose_symm_of_eq_add (mem_antidiagonal.mp hp).symm]

theorem w219989 (A T : R →+ R) (h : ∀ f g, T (f * g) = A f * g + f * T g) (f g : R) :
    v394681 T (f * g) = v394681 A f * v394681 T g := by
  ext n
  rw [coeff_mul, w161132, v349721 A T h, smul_sum]
  refine sum_congr rfl fun p hp => ?_
  obtain ⟨i, j⟩ := p
  have hij : i + j = n := mem_antidiagonal.mp hp
  subst hij
  rw [w161132, w161132, smul_mul_smul_comm, ← Nat.cast_smul_eq_nsmul ℚ, smul_smul]
  congr 1
  have h1 : (i + j).choose i * i.factorial * j.factorial = (i + j).factorial := by
    rw [Nat.choose_symm_add]; exact Nat.add_choose_mul_factorial_mul_factorial i j
  have hi : (i.factorial : ℚ) ≠ 0 := by positivity
  have hj : (j.factorial : ℚ) ≠ 0 := by positivity
  have hn : ((i + j).factorial : ℚ) ≠ 0 := by positivity
  field_simp
  exact_mod_cast h1

end w439130.w902588.w647378.w287671
