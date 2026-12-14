module

public import P.M06834
public import P.M67033

@[expose] public section

noncomputable section

namespace w920300.w403676.w072990

open w357961 w357961.v746865 w357961.w904492 Matrix Polynomial

variable {A : v746865} {k : ℕ}

theorem w899946 (c : ℤ) (b N : ℕ) (f : ℤ[X]) (hf : f.natDegree < N) (a : Fin b) :
    ∑ n : Fin N, w920300.w403676.w364719.w785500 c b N a n * f.coeff n =
      (f.comp (Polynomial.X + Polynomial.C c)).coeff a := by
  rw [Polynomial.comp_eq_sum_left, Polynomial.sum_over_range' _ (fun n => by simp) N hf,
    Polynomial.finset_sum_coeff, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_add_C_pow]
  simp only [w920300.w403676.w364719.w785500, Matrix.of_apply]
  ring

theorem w919626 (F : w831772 A k) (w : Fin k) : (F.w313477 w).natDegree ≤ k - 1 := by
  unfold w831772.w313477
  apply le_of_eq
  rw [Polynomial.natDegree_finsetProd_X_sub_C_eq_card, Finset.card_erase_of_mem (Finset.mem_univ w),
    Finset.card_univ, Fintype.card_fin]

theorem w380188 (F : w831772 A k) (j : Fin (2 * F.w669257)) (w : Fin k) :
    ((Polynomial.X - Polynomial.C (F.node w)) ^ (j : ℕ) * F.w313477 w ^ (2 * F.w669257)).natDegree <
      k * (2 * F.w669257) := by
  have h1 := Polynomial.natDegree_mul_le (p := (Polynomial.X - Polynomial.C (F.node w)) ^ (j : ℕ))
    (q := F.w313477 w ^ (2 * F.w669257))
  have h2 : ((Polynomial.X - Polynomial.C (F.node w)) ^ (j : ℕ)).natDegree ≤ (j : ℕ) :=
    Polynomial.natDegree_pow_le_of_le _ (Polynomial.natDegree_X_sub_C_le _) |>.trans (by simp)
  have h3 : (F.w313477 w ^ (2 * F.w669257)).natDegree ≤ 2 * F.w669257 * (k - 1) :=
    Polynomial.natDegree_pow_le_of_le _ (w919626 F w)
  have hj := j.2
  have hk := F.two_le
  have h4 : 2 * F.w669257 * (k - 1) + 2 * F.w669257 = k * (2 * F.w669257) := by
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    ring
  omega

theorem w401510 (F : w831772 A k) (v : Fin k) :
    ∃ T : Matrix (Fin (2 * F.w669257)) (Fin (2 * F.w669257)) ℤ, (∀ i j, i < j → T i j = 0) ∧
      (∀ i, T i i = F.w739387 v ^ (2 * F.w669257)) ∧
      w920300.w403676.w364719.w785500 (F.node v) (2 * F.w669257) (k * (2 * F.w669257)) * F.v139598 =
        T * w996693 ℤ (fun j : Fin (2 * F.w669257) => (j, v)) := by
  set Q : ℤ[X] := (F.w313477 v).comp (Polynomial.X + Polynomial.C (F.node v)) with hQ
  have w307765 : Q.coeff 0 = F.w739387 v := by
    rw [Polynomial.coeff_zero_eq_eval_zero, hQ, Polynomial.eval_comp, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_C, zero_add, w831772.w739387]
  refine ⟨Matrix.of fun a j => ((Polynomial.X : ℤ[X]) ^ (j : ℕ) * Q ^ (2 * F.w669257)).coeff a,
    fun a j h => ?_, fun a => ?_, ?_⟩
  · simp only [Matrix.of_apply]
    rw [mul_comm, Polynomial.coeff_mul_X_pow', if_neg (not_le.2 (show (a : ℕ) < j from h))]
  · simp only [Matrix.of_apply]
    rw [mul_comm, Polynomial.coeff_mul_X_pow', if_pos le_rfl, Nat.sub_self,
      Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_pow, ← Polynomial.coeff_zero_eq_eval_zero, w307765]
  · ext a ⟨j, w⟩
    rw [Matrix.mul_apply, Matrix.mul_apply]
    simp only [w831772.v139598, Matrix.of_apply]
    rw [w899946 _ _ _ _ (w380188 F j w)]
    simp only [w996693, Prod.mk.injEq]
    by_cases hw : w = v
    · subst hw
      simp only [and_true, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]
      rw [Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.pow_comp, Polynomial.sub_comp,
        Polynomial.X_comp, Polynomial.C_comp, add_sub_cancel_right]
    · simp only [hw, and_false, if_false, mul_zero, Finset.sum_const_zero]
      have hX : (Polynomial.X : ℤ[X]) ∣ (F.w313477 w).comp (Polynomial.X + Polynomial.C (F.node v)) := by
        rw [Polynomial.X_dvd_iff, Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_comp,
          Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, zero_add, w831772.w313477,
          Polynomial.eval_prod]
        exact Finset.prod_eq_zero (Finset.mem_erase.2 ⟨Ne.symm hw, Finset.mem_univ v⟩) (by simp)
      have hd : (Polynomial.X : ℤ[X]) ^ (2 * F.w669257) ∣
          ((Polynomial.X - Polynomial.C (F.node w)) ^ (j : ℕ) * F.w313477 w ^ (2 * F.w669257)).comp
            (Polynomial.X + Polynomial.C (F.node v)) := by
        rw [Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.pow_comp]
        exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd hX _) _
      exact (Polynomial.X_pow_dvd_iff.1 hd) a a.2

end w920300.w403676.w072990
