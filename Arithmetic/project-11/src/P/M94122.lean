import P.M97494

section

noncomputable section
namespace w403962.w820376.w552837
open Polynomial

variable {R : Type} [CommRing R]

private def w008098 {n : ℕ} (a : Fin n → R) (i : ℕ) : R := if h : i < n then a ⟨i, h⟩ else 0

private def w459354 {n : ℕ} (a : Fin n → R) (k : ℕ) : R[X] :=
  ∏ i ∈ Finset.range k, (X - C (w008098 a i))

private theorem w053899 {n : ℕ} (a : Fin n → R) (k : ℕ) :
    w459354 a (k + 1) = w459354 a k * (X - C (w008098 a k)) :=
  Finset.prod_range_succ _ _

private theorem w221507 {n : ℕ} (a : Fin n → R) (k : ℕ) : (w459354 a k).Monic :=
  monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _

private theorem w010818 [Nontrivial R] {n : ℕ} (a : Fin n → R) (k : ℕ) :
    (w459354 a k).natDegree = k := by
  rw [w459354, natDegree_prod_of_monic _ _ fun _ _ => monic_X_sub_C _]
  simp

private theorem w102419 {n : ℕ} (a : Fin n → R) : w459354 a n = ∏ i,
    (X - C (a i)) := by
  rw [w459354, ← Fin.prod_univ_eq_prod_range]
  simp [w008098]

private def w072576 {n : ℕ} (a : Fin n → R) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i k => (w459354 a k).coeff i

private def w360468 {n : ℕ} (a : Fin n → R) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun j k => if j = k then a k else if (j : ℕ) = k + 1 then 1 else 0

private theorem w900489 [Nontrivial R] {n : ℕ} (a : Fin n → R) :
    IsUnit (w072576 a) := by
  have ht := Matrix.matrixOfPolynomials_isUpperTriangular (fun k : Fin n => w459354 a k)
    fun k => (w010818 a k).le
  rw [Matrix.isUnit_iff_isUnit_det, w072576, Matrix.det_of_isUpperTriangular ht]
  have hd : ∀ k : Fin n, (w459354 a k).coeff k = 1 := fun k => by
    have := (w221507 a k).coeff_natDegree
    rwa [w010818] at this
  simp [hd]

private theorem w269146 {n : ℕ} (g p : R[X]) (i : Fin n) :
    ∑ j, w573890 n g i j * p.coeff j = (X * p).coeff i - g.coeff i * p.coeff (n - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := i.isLt; omega⟩
  rw [Fin.sum_univ_castSucc]
  simp only [w573890, Matrix.of_apply, Fin.val_castSucc, Fin.val_last, add_tsub_cancel_right]
  have w713276 : ∀ j : Fin m, ¬ (j : ℕ) + 1 = m + 1 := fun j => by have := j.isLt; omega
  simp only [w713276, ite_false, ite_true, ite_mul, one_mul, zero_mul]
  induction i using Fin.cases with
  | zero => simp
  | succ i =>
    rw [Finset.sum_eq_single i]
    · simp [coeff_X_mul]; ring
    · intro j _ hj
      have : (i : ℕ) ≠ j := fun h => hj (Fin.ext h.symm)
      simp [this]
    · simp

private theorem w905838 [Nontrivial R] {n : ℕ} (a : Fin n → R) :
    w573890 n (∏ i, (X - C (a i))) * w072576 a = w072576 a * w360468 a := by
  ext i k
  rw [Matrix.mul_apply, Matrix.mul_apply]
  simp only [w072576, Matrix.of_apply]
  rw [w269146]
  have hsplit : ∀ j : Fin n, (w459354 a j).coeff i * w360468 a j k =
      (if j = k then (w459354 a k).coeff i * a k else 0) +
        (if (j : ℕ) = k + 1 then (w459354 a j).coeff i else 0) := fun j => by
    simp only [w360468, Matrix.of_apply]
    by_cases h : j = k
    · subst h; simp
    · simp [h]
  simp only [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hk : w008098 a k = a k := by simp [w008098]
  have hsucc := congrArg (fun p => p.coeff (i : ℕ)) (w053899 a k)
  simp only [hk, mul_sub, coeff_sub, coeff_mul_C] at hsucc
  rw [← w102419, mul_comm (w459354 a k) X] at *
  by_cases hlt : (k : ℕ) + 1 < n
  · rw [Finset.sum_eq_single ⟨k + 1, hlt⟩]
    · have h0 : (w459354 a k).coeff (n - 1) = 0 :=
        coeff_eq_zero_of_natDegree_lt (by rw [w010818]; omega)
      simp only [ite_true, h0, mul_zero, sub_zero]
      rw [hsucc]; ring
    · intro j _ hj
      have : ¬ (j : ℕ) = k + 1 := fun h => hj (Fin.ext h)
      simp [this]
    · simp
  · have hn : n = (k : ℕ) + 1 := by have := k.isLt; omega
    have h1 : (w459354 a k).coeff    (n - 1) = 1 := by
      have := (w221507 a k).coeff_natDegree
      rw [w010818] at this
      rwa [show n - 1 = (k : ℕ) by omega]
    have hz : ∀ j : Fin n, ¬ (j : ℕ) = k + 1 := fun j => by have := j.isLt; omega
    simp only [hz, ite_false, Finset.sum_const_zero, add_zero, h1, mul_one]
    rw [congrArg (w459354 a) hn, hsucc]; ring

private theorem w519098 {n : ℕ} {A B : Matrix (Fin n) (Fin n) R}
    (hA : A.IsLowerTriangular)
    (hB : B.IsLowerTriangular) (i : Fin n) : (A * B) i i = A i i * B i i := by
  rw [Matrix.mul_apply, Finset.sum_eq_single i]
  · intro j _ hj
    rcases lt_or_gt_of_ne hj with h | h
    · rw [hB (show OrderDual.toDual i < OrderDual.toDual j from h), mul_zero]
    · rw [hA (show OrderDual.toDual j < OrderDual.toDual i from h), zero_mul]
  · simp

private theorem w139096 {n : ℕ} {A : Matrix (Fin n) (Fin n) R}
    (hA : A.IsLowerTriangular)
    (h : R[X]) : (aeval A h).IsLowerTriangular ∧ ∀ i, aeval A h i i = h.eval (A i i) := by
  induction h using Polynomial.induction_on with
  | C c =>
    rw [aeval_C, Matrix.algebraMap_eq_diagonal]
    exact ⟨Matrix.blockTriangular_diagonal _, fun i => by simp⟩
  | add p q hp hq =>
    rw [map_add]
    exact ⟨hp.1.add hq.1, fun i => by simp [hp.2, hq.2]⟩
  | monomial k c ih =>
    have he : aeval A (C c * X ^ (k + 1)) = aeval A (C c * X ^ k) * A := by
      simp only [map_mul, map_pow, aeval_X, pow_succ, mul_assoc]
    rw [he]
    exact ⟨ih.1.mul hA, fun i => by
      rw [w519098 ih.1 hA, ih.2]; simp [pow_succ, mul_assoc]⟩

private theorem w344643 {n : ℕ} {M P L : Matrix (Fin n) (Fin n) R} (hML : M * P = P * L)
    (h : R[X]) : aeval M h * P = P * aeval L h := by
  induction h using Polynomial.induction_on with
  | C c => simp [Algebra.commutes]
  | add p q hp hq => rw [map_add, map_add, add_mul, mul_add, hp, hq]
  | monomial k c ih =>
    have he : ∀ A : Matrix (Fin n) (Fin n) R, aeval A (C c * X ^ (k + 1)) =
        aeval A (C c * X ^ k) * A := by
      intro A; simp only [map_mul, map_pow, aeval_X, pow_succ, mul_assoc]
    rw [he, he, mul_assoc, hML, ← mul_assoc, ih, mul_assoc]

theorem w729455 : w558153 := by
  intro R _ _ _ n a h
  obtain ⟨U, hU⟩ := w900489 a
  have hL : (w360468 a).IsLowerTriangular :=
      fun j k (hjk : OrderDual.toDual k < OrderDual.toDual j) => by
    have w195378 : j < k := hjk
    have h1 : j ≠ k := w195378.ne
    have h2 : ¬ (j : ℕ) = k + 1 := by have : (j : ℕ) < k := w195378; omega
    simp [w360468, h1, h2]
  have hconj : aeval (w573890 n (∏ i, (X - C (a i)))) h =
      (U : Matrix (Fin n) (Fin n) R) * aeval (w360468 a) h * (U : Matrix (Fin n) (Fin n) R)⁻¹ := by
    rw [hU, ← w344643 (w905838 a) h, ← hU, ← Matrix.coe_units_inv,
      mul_assoc, Units.mul_inv, mul_one]
  rw [hconj, Matrix.charpoly_units_conj, ← Matrix.charpoly_transpose]
  have hT : (aeval (w360468 a) h).transpose.IsUpperTriangular := fun i j (hij : j < i) =>
    (w139096 hL h).1 (show OrderDual.toDual i < OrderDual.toDual j from hij)
  refine (Matrix.charpoly_of_isUpperTriangular _ hT).trans (Finset.prod_congr rfl fun i _ => ?_)
  rw [Matrix.transpose_apply, (w139096 hL h).2]
  simp [w360468]

end w403962.w820376.w552837
