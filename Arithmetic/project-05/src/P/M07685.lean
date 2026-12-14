module
public import Mathlib

@[expose] public section

noncomputable section
namespace w387988.w607049

theorem w498797 {K : Type} [Field K] {c d : ℕ}
    (A : Matrix (Fin c) (Fin c ⊕ Fin d) K) (h : (Matrix.of fun i j => A i (.inl j)).det ≠ 0)
    (j : Fin d) :
    A.mulVec (Sum.elim (-(Matrix.of fun i j => A i (.inl j))⁻¹.mulVec fun i => A i (.inr j))
      (Pi.single j 1)) = 0 := by
  set B : Matrix (Fin c) (Fin c) K := Matrix.of fun i j => A i (.inl j) with hB
  set b : Fin c → K := fun i => A i (.inr j) with hb
  have hu : IsUnit B.det := isUnit_iff_ne_zero.mpr h
  have key : B.mulVec (-(B⁻¹.mulVec b)) = -b := by
    rw [Matrix.mulVec_neg, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hu, Matrix.one_mulVec]
  ext i
  have hi := congrFun key i
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    Pi.zero_apply, Pi.neg_apply, hB, hb, Matrix.of_apply] at hi ⊢
  rw [hi]
  simp [Pi.single_apply, mul_comm]

section Transport

variable {K R L : Type} [Field K] [CommRing R] [CommRing L] [Nontrivial L] [Algebra R L]
  (e : K →+* L) {m : Type} [Fintype m] [DecidableEq m] {A : Matrix m m K} {M : Matrix m m R}

omit [Nontrivial L] in
theorem w981895 (h : ∀ i j, e (A i j) = algebraMap R L (M i j)) :
    e A.det = algebraMap R L M.det := by
  rw [RingHom.map_det, RingHom.map_det]
  congr 1
  ext i j
  exact h i j

theorem w856101 (h : ∀ i j, e (A i j) = algebraMap R L (M i j))
    (hM : IsUnit M.det) : A.det ≠ 0 := by
  intro h0
  have hd := w981895 e h
  rw [h0, map_zero] at hd
  exact (hM.map (algebraMap R L)).ne_zero hd.symm

theorem w176616 (h : ∀ i j, e (A i j) = algebraMap R L (M i j))
    (hM : IsUnit M.det) (i j : m) : e (A⁻¹ i j) = algebraMap R L (M⁻¹ i j) := by
  have hA : IsUnit A.det := isUnit_iff_ne_zero.mpr (w856101 e h hM)
  have hinv : e (Ring.inverse A.det) = algebraMap R L (Ring.inverse M.det) := by
    have h1 : e (Ring.inverse A.det) * algebraMap R L M.det = 1 := by
      rw [← w981895 e h, ← map_mul, Ring.inverse_mul_cancel _ hA, map_one]
    have h2 : algebraMap R L (Ring.inverse M.det) * algebraMap R L M.det = 1 := by
      rw [← map_mul, Ring.inverse_mul_cancel _ hM, map_one]
    exact (hM.map (algebraMap R L)).mul_left_inj.mp (h1.trans h2.symm)
  have hadj : e (A.adjugate i j) = algebraMap R L (M.adjugate i j) := by
    have w428092 : e.mapMatrix A = (algebraMap R L).mapMatrix M := by
      ext k l
      exact h k l
    have := congrArg (fun N : Matrix m m L => N i j)
      ((RingHom.map_adjugate e A).trans ((congrArg Matrix.adjugate w428092).trans
        (RingHom.map_adjugate (algebraMap R L) M).symm))
    simpa using this
  rw [Matrix.inv_def, Matrix.inv_def, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul,
    smul_eq_mul, map_mul, map_mul, hinv, hadj]

end Transport

end w387988.w607049
