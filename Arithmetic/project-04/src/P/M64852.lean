module
public import P.M46447

@[expose] public section
namespace w387988

private theorem w922843 {R : Type*} [CommRing R] {l : ℕ} (hl : 0 < l)
    (v : Fin l → R) (t : R) (w573381 : ∀ j, v j ^ l = t) :
    Matrix.vandermonde v * w440630 l t = Matrix.diagonal v * Matrix.vandermonde v := by
  ext j i
  rw [Matrix.mul_apply, Matrix.diagonal_mul, Matrix.vandermonde_apply, ← pow_succ']
  simp only [Matrix.vandermonde_apply, w440630, Matrix.of_apply]
  by_cases h : (i : ℕ) + 1 < l
  · rw [Finset.sum_eq_single ⟨(i : ℕ) + 1, h⟩]
    · simp
    · intro s _ hs
      have h1 : (s : ℕ) ≠ i + 1 := fun e => hs (Fin.ext e)
      have h2 : (i : ℕ) + 1 ≠ l := by omega
      simp [h1, h2]
    · simp
  · have w425870 : (i : ℕ) + 1 = l := by omega
    rw [Finset.sum_eq_single ⟨0, hl⟩]
    · simp [w425870, w573381, hl.ne]
    · intro s _ hs
      have h1 : (s : ℕ) ≠ 0 := fun e =>   hs (Fin.ext e)
      have h2 : (s : ℕ) ≠ i + 1 := by     omega
      simp [h1, h2]
    · simp

private theorem w529066 {R : Type*} [CommRing R] {l : ℕ} (hl : 0 < l)
    (v : Fin l → R) (t : R) (w573381 : ∀ j, v j ^ l = t) (n : ℕ) :
    Matrix.vandermonde v * w440630 l t ^ n = Matrix.diagonal v ^ n * Matrix.vandermonde v := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ← mul_assoc, ih, mul_assoc, w922843 hl v t w573381, ← mul_assoc,
      ← pow_succ]

theorem w795191 {R : Type*} [CommRing R] [Algebra ℂ R] {l : ℕ}
    (hl : 0 < l) {x : ℂ} (hx : x ≠ 0) (g : Fin l → R) :
    ∏ j : Fin l, (Polynomial.X - Polynomial.C (∑ r : Fin l,
      (Complex.exp (2 * Real.pi * Complex.I * (j : ℕ) / l) * x) ^ (r : ℕ) • g r)) =
    (w451496 l (algebraMap ℂ R (x ^ l)) g).charpoly := by
  classical
  set ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / l) with w151379
  have hω : IsPrimitiveRoot ω l := Complex.isPrimitiveRoot_exp l hl.ne'
  set y : Fin l → ℂ := fun j => Complex.exp (2 * Real.pi * Complex.I * (j : ℕ) / l) * x with hy
  have w397714 : ∀ j : Fin l, y j = ω ^ (j : ℕ) * x := by
    intro j
    simp only [hy, w151379, ← Complex.exp_nat_mul]
    congr 2
    ring
  have w352298 : ∀ j, y j ^ l = x ^ l := by
    intro j
    rw [w397714, mul_pow, ← pow_mul, mul_comm (j : ℕ) l, pow_mul, hω.pow_eq_one, one_pow, one_mul]
  have hinj : Function.Injective y := by
    intro i j h
    rw [w397714, w397714] at h
    exact Fin.ext (hω.pow_inj i.isLt j.isLt (mul_right_cancel₀ hx h))
  set v : Fin l → R := fun j => algebraMap ℂ R (y j) with w826706
  have w573381 : ∀ j, v j ^ l = algebraMap ℂ R (x ^ l) := by
    intro j
    simp only [w826706, ← map_pow, w352298]
  have hW : Matrix.vandermonde v = (algebraMap ℂ R).mapMatrix (Matrix.vandermonde y) := by
    ext i j
    simp [w826706, Matrix.vandermonde_apply, map_pow]
  have w557112 : IsUnit (Matrix.vandermonde v).det := by
    rw [hW, ← RingHom.map_det]
    exact (Ne.isUnit (Matrix.det_vandermonde_ne_zero_iff.mpr hinj)).map _
  set d : Fin l → R := fun j => ∑ r : Fin l, y j ^ (r : ℕ) • g r with hd
  have hD : Matrix.vandermonde v * w451496 l (algebraMap ℂ R (x ^ l)) g =
      Matrix.diagonal d * Matrix.vandermonde v := by
    rw [w451496, Finset.mul_sum]
    simp_rw [Matrix.mul_smul, w529066 hl v _ w573381, Matrix.diagonal_pow,
      ← Matrix.smul_mul]
    rw [← Finset.sum_mul]
    congr 1
    ext i k
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.diagonal_apply]
    split_ifs with h
    · subst h
      simp [hd, w826706, Algebra.smul_def, map_pow, mul_comm]
    · simp
  have hN : w451496 l (algebraMap ℂ R (x ^ l)) g =
      (Matrix.vandermonde v)⁻¹ * Matrix.diagonal d * Matrix.vandermonde v := by
    calc w451496 l (algebraMap ℂ R (x ^ l)) g
        = (Matrix.vandermonde v)⁻¹ * Matrix.vandermonde v *
            w451496 l (algebraMap ℂ R (x ^ l)) g := by
          rw [Matrix.nonsing_inv_mul _ w557112, one_mul]
      _ = (Matrix.vandermonde v)⁻¹ * Matrix.diagonal d * Matrix.vandermonde v := by
          rw [mul_assoc, hD, ← mul_assoc]
  have hconj := Matrix.charpoly_units_conj' ((Matrix.isUnit_iff_isUnit_det _).mpr w557112).unit
    (Matrix.diagonal d)
  rw [IsUnit.unit_spec] at hconj
  rw [hN, hconj, Matrix.charpoly_diagonal]

end w387988
