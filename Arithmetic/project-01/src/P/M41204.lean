import P.M90018
import P.M43381

set_option autoImplicit false
noncomputable section
namespace w872523.P.w838319
open Matrix
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem w659297 (e : ι ≃ Fin (Fintype.card ι)) (A : Matrix (Fin (Fintype.card ι)) (Fin (Fintype.card ι)) ℝ)
    (hA : A.PosDef) (hs : ∀ i j, |A i j| ≤ (Fintype.card ι : ℝ) * A j j)
    (hf : ∀ x : Fin (Fintype.card ι) → ℝ,
      ∑ i, A i i * x i ^ 2 ≤ ((Fintype.card ι + 1).factorial : ℝ) * (x ⬝ᵥ A *ᵥ x)) :
    w810138.w654877 (1 / ((Fintype.card ι + 1).factorial : ℝ)) (A.submatrix e e) (fun i => A (e i) (e i)) := by
  have hS : A.IsSymm := isHermitian_iff_isSymm.1 hA.isHermitian
  have hc : (0 : ℝ) < ((Fintype.card ι + 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos _
  have hn : (Fintype.card ι : ℝ) ≤ ((Fintype.card ι + 1).factorial : ℝ) := by
    exact_mod_cast (Nat.self_le_factorial _).trans (Nat.factorial_le (Nat.le_succ _))
  refine ⟨hS.submatrix e, fun i => hA.diag_pos, fun i j => ?_, fun m => ?_⟩
  · simp only [submatrix_apply]
    rw [hS.apply (e j) (e i), div_mul_eq_mul_div, one_mul, div_le_iff₀ hc]
    exact (hs (e j) (e i)).trans ((mul_le_mul_of_nonneg_right hn hA.diag_pos.le).trans_eq (mul_comm _ _))
  · have hsum : ∑ i, A (e i) (e i) * m i ^ 2 = ∑ k, A k k * (m ∘ e.symm) k ^ 2 :=
      Fintype.sum_equiv e _ _ (fun i => by simp)
    have hq : m ⬝ᵥ (A.submatrix e e) *ᵥ m = (m ∘ e.symm) ⬝ᵥ A *ᵥ (m ∘ e.symm) := by
      rw [submatrix_mulVec_equiv, ← comp_equiv_symm_dotProduct]
    beta_reduce
    rw [hsum, hq, div_mul_eq_mul_div, one_mul, div_le_iff₀ hc, mul_comm]
    exact hf _

theorem w733344 {k : ℕ} (e : ι ≃ Fin k) (U : GL (Fin k) ℤ) (Q : Matrix ι ι ℝ) : ∃ γ : GL ι ℤ,
    (v930430 ℝ γ.1)ᵀ * Q * v930430 ℝ γ.1 = ((U.1.map (Int.cast : ℤ → ℝ))ᵀ * Q.submatrix e.symm e.symm *
      U.1.map (Int.cast : ℤ → ℝ)).submatrix e e := by
  refine ⟨⟨U.1.submatrix e e, (U⁻¹).1.submatrix e e, ?_, ?_⟩, ?_⟩
  · rw [submatrix_mul_equiv, Units.mul_inv, submatrix_one_equiv]
  · rw [submatrix_mul_equiv, Units.inv_mul, submatrix_one_equiv]
  · have hQ : (Q.submatrix e.symm e.symm).submatrix e e = Q := by simp
    show ((U.1.map (Int.cast : ℤ → ℝ)).submatrix e e)ᵀ * Q * (U.1.map (Int.cast : ℤ → ℝ)).submatrix e e = _
    conv_lhs => rw [← hQ]
    rw [transpose_submatrix, submatrix_mul_equiv, submatrix_mul_equiv]

end w872523.P.w838319

theorem w872523.P.w270717 : w872523.w411545 := by
  intro ι _ _ Q hQ
  obtain ⟨U, hU⟩ := w595962.w817220 (hQ.submatrix (Fintype.equivFin ι).symm.injective)
  obtain ⟨γ, hγ⟩ := w872523.P.w838319.w733344 (Fintype.equivFin ι) U Q
  refine ⟨γ, ?_⟩
  rw [hγ]
  exact ⟨_, w872523.P.w838319.w659297 (Fintype.equivFin ι) _
    (w595962.w714439 (hQ.submatrix (Fintype.equivFin ι).symm.injective) U) hU.size hU.form⟩
