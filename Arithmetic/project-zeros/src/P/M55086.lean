module

public import P.M14884
public import P.M80787

@[expose] public section

noncomputable section

namespace w920300.w403676.w978382.w490973

open w357961 w357961.v746865 w357961.w904492 Matrix Polynomial w903466 w920300.w403676 w920300.w403676.w978382

variable {k : ℕ} (node : Fin k → ℤ)

private theorem w898236 : (w607290 node).Monic :=
  monic_prod_of_monic _ _ fun w _ => monic_X_sub_C _

private theorem w141612 : (w607290 node).natDegree = k := by
  unfold w607290
  rw [natDegree_prod_of_monic _ _ fun w _ => monic_X_sub_C _,
    Finset.sum_congr rfl fun w _ => natDegree_X_sub_C (node w)]
  simp

private theorem w497369 (i j : ℕ) : (Polynomial.X ^ i * w607290 node ^ j : ℤ[X]).Monic :=
  (monic_X_pow i).mul ((w898236 node).pow j)

private theorem w141470 (i j : ℕ) : (Polynomial.X ^ i * w607290 node ^ j : ℤ[X]).natDegree = i + k * j := by
  rw [(monic_X_pow i).natDegree_mul ((w898236 node).pow j), natDegree_X_pow,
    (w898236 node).natDegree_pow, w141612, Nat.mul_comm]

private theorem w481464 {R : ℕ} (p : Fin (2 * R) × Fin k) :
    (w714982 R p : ℕ) = p.2 + k * p.1 := rfl

theorem w199652 {R : ℕ} {n : Fin (2 * R * k)} {p : Fin (2 * R) × Fin k} (h : (w714982 R p : ℕ) < n) :
    w279570 node R n p = 0 := by
  simp only [w279570, Matrix.of_apply]
  apply coeff_eq_zero_of_natDegree_lt
  rw [w141470]
  rw [w481464] at h
  exact h

theorem w537571 {R : ℕ} (p : Fin (2 * R) × Fin k) : w279570 node R (w714982 R p) p = 1 := by
  simp only [w279570, Matrix.of_apply]
  rw [w481464, ← w141470]
  apply Monic.coeff_natDegree
  exact w497369 ..

theorem w085804 {W : Type} [AddCommGroup W] [Module ℚ W] {R : ℕ} (y : Fin (2 * R * k) → W) (d : ℕ)
    (hy : ∀ n : Fin (2 * R * k), d < (n : ℕ) → y n = 0) :
    ∃ x : Fin (2 * R) × Fin k → W, v089970 W (w837720 ℚ (w279570 node R)) x = y ∧
      ∀ p, d < (w714982 R p : ℕ) → x p = 0 := by
  classical
  set B : Matrix (Fin (2 * R * k)) (Fin (2 * R) × Fin k) ℚ := w837720 ℚ (w279570 node R) with hB
  set e : Fin (2 * R) × Fin k ≃ Fin (2 * R * k) := w714982 R with he
  set B' : Matrix (Fin (2 * R * k)) (Fin (2 * R * k)) ℚ := B.submatrix id e.symm with hB'
  have hentry : ∀ a b, B' a b = ((w279570 node R a (e.symm b) : ℤ) : ℚ) := fun a b => rfl
  have w631905 : B'.IsUpperTriangular := by
    intro a b hab
    rw [hentry, w199652 node (by rw [he, Equiv.apply_symm_apply]; exact hab), Int.cast_zero]
  have hdiag : ∀ a, B' a a = 1 := by
    intro a
    have h1 := w537571 node (e.symm a)
    rw [← he, Equiv.apply_symm_apply] at h1
    rw [hentry, h1, Int.cast_one]
  have w557112 : B'.det = 1 := by
    rw [det_of_isUpperTriangular w631905]
    simp [hdiag]
  have : Invertible B'.det := invertibleOfNonzero (by rw [w557112]; exact one_ne_zero)
  have : Invertible B' := Matrix.invertibleOfDetInvertible B'
  have hmul : B' * B'⁻¹ = 1 := Matrix.mul_inv_of_invertible B'
  have w170654 : B'⁻¹.IsUpperTriangular := blockTriangular_inv_of_blockTriangular w631905
  refine ⟨fun p => v089970 W B'⁻¹ y (e p), ?_, ?_⟩
  · have h2 : v089970 W B' (v089970 W B'⁻¹ y) = v089970 W B (fun p => v089970 W B'⁻¹ y (e p)) := by
      rw [hB', w041254]
      rfl
    rw [← h2, ← w963817, hmul, v834731]
  · intro p hp
    show v089970 W B'⁻¹ y (e p) = 0
    rw [w830422]
    apply Finset.sum_eq_zero
    intro n _
    by_cases hn : d < (n : ℕ)
    · rw [hy n hn, _root_.smul_zero]
    · have hlt : n < e p := by
        rw [Fin.lt_def]
        omega
      rw [w170654 hlt, _root_.zero_smul]


end w920300.w403676.w978382.w490973
