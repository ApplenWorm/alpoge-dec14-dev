module
public import P.M55143

@[expose] public section

namespace w387988.v622112

open Matrix Polynomial
open scoped Classical

variable {p : ℕ} [Fact p.Prime] {J : Matrix (Fin 2) (Fin 2) (ZMod p)}

private noncomputable def w156426 (d : ZMod p) : ℕ → Polynomial (ZMod p) × Polynomial (ZMod p)
  | 0 => (1, 0)
  | k + 1 => (X * (w156426 d k).1 + C d * (w156426 d k).2, (w156426 d k).1 + X * (w156426 d k).2)

private theorem w621144 (w513829 : w903213 J) (k : ℕ) (t : ZMod p) :
    (t • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) + J) ^ k =
      (w156426 (-J.det) k).1.eval t • 1 + (w156426 (-J.det) k).2.eval t • J := by
  induction k with
  | zero => simp [w156426]
  | succ k ih =>
    rw [pow_succ, ih]
    simp only [w156426, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
      w903213.v806608 w513829, smul_smul, eval_add, eval_mul, eval_X, eval_C]
    module

private theorem w288417 (d : ZMod p) (k : ℕ) :
    (w156426 d k).1.natDegree ≤ k ∧ (w156426 d k).1.coeff k = 1 ∧
      (w156426 d k).2.natDegree ≤ k - 1 ∧ (w156426 d k).2.coeff (k - 1) = k := by
  induction k with
  | zero => simp [w156426]
  | succ k ih =>
    obtain ⟨hP, hPc, hQ, w894379⟩ := ih
    rcases k with _ | m
    · simp [w156426]
    · have hX : ∀ f : Polynomial (ZMod p), (X * f).natDegree ≤ f.natDegree + 1 := fun f =>
        (natDegree_mul_le).trans (by have := natDegree_X_le (R := ZMod p); omega)
      simp only [Nat.add_sub_cancel] at hQ w894379 ⊢
      refine ⟨?_, ?_, ?_, ?_⟩
      · exact natDegree_add_le_of_degree_le ((hX _).trans (by omega))
          ((natDegree_C_mul_le _ _).trans (by omega))
      · rw [w156426, coeff_add, coeff_X_mul, hPc, coeff_C_mul,
          coeff_eq_zero_of_natDegree_lt (by omega), mul_zero, add_zero]
      · exact natDegree_add_le_of_degree_le hP ((hX _).trans (by omega))
      · rw [w156426, coeff_add, coeff_X_mul, hPc, w894379]
        push_cast
        ring

theorem w903213.v560693 (w513829 : w903213 J) (k : ℕ) :
    ∃ P Q : Polynomial (ZMod p), Q.natDegree ≤ k - 1 ∧ Q.coeff (k - 1) = k ∧
      ∀ t : ZMod p, (t • (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) + J) ^ k = P.eval t • 1 + Q.eval t • J :=
  ⟨_, _, (w288417 _ k).2.2.1, (w288417 _ k).2.2.2, w621144 w513829 k⟩

end w387988.v622112
