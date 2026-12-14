import Mathlib.Analysis.Matrix.Order
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import P.M19748

namespace w595962

open Matrix Polynomial Finset

variable {κ : Type} [Fintype κ] {l : κ → ℝ} {χ : ℤ[X]} {t : ℕ}

open scoped MatrixOrder in
theorem w463707 [DecidableEq κ] {h : Matrix κ κ ℤ} {P : Matrix κ κ ℝ} (hP : P.PosDef)
    (hh : (P * h.map ((↑) : ℤ → ℝ)).PosDef) : ∃ l : κ → ℝ, (∀ i, 0 < l i) ∧
      h.charpoly.map (algebraMap ℤ ℝ) = ∏ i, (X - C (l i)) ∧ (h.trace : ℝ) = ∑ i, l i := by
  obtain ⟨U, hU, e⟩ :=
    CStarAlgebra.isStrictlyPositive_iff_eq_star_mul_self.1 hP.inv.isStrictlyPositive
  have A := hh.mul_mul_conjTranspose_same (vecMul_injective_of_isUnit hU)
  have f : h.map ((↑) : ℤ → ℝ) = Uᴴ * (U * (P * h.map ((↑) : ℤ → ℝ))) := by
    rw [← Matrix.mul_assoc, ← star_eq_conjTranspose, ← e,
      nonsing_inv_mul_cancel_left _ _ ((isUnit_iff_isUnit_det _).1 hP.isUnit)]
  refine ⟨A.1.eigenvalues, A.eigenvalues_pos, ?_, ?_⟩
  · rw [← charpoly_map, show h.map (algebraMap ℤ ℝ) = _ from f, charpoly_mul_comm, A.1.charpoly_eq]
    rfl
  · exact (show (h.trace : ℝ) = (h.map ((↑) : ℤ → ℝ)).trace by
      simp [trace]).trans ((congrArg trace f).trans
      ((trace_mul_comm _ _).trans A.1.trace_eq_sum_eigenvalues))

omit [Fintype κ] in
private theorem w839294 (hl : ∀ i, 0 < l i) (s : Finset κ) (k : ℕ) :
    0 ≤ (∏ i ∈ s, (X + C (l i))).coeff k := by
  classical
  induction s using Finset.induction_on generalizing k with
  | empty => rw [prod_empty, coeff_one]; positivity
  | insert a s o ih =>
    rw [prod_insert o, add_mul, coeff_add, coeff_C_mul]
    refine add_nonneg ?_ (mul_nonneg (hl a).le (ih k))
    cases k with
    | zero => simp
    | succ k => rw [coeff_X_mul]; exact ih k

theorem w970788 (hl : ∀ i, 0 < l i) (hχ : χ.map (algebraMap ℤ ℝ) = ∏ i, (X - C (l i))) :
    ∃ (n : ℕ) (c : ℕ → ℕ) (E O : ℤ[X]), E = ∑ k ∈ range n, (if Even k then c k else 0) • X ^ k ∧
      O = ∑ k ∈ range n, (if Even k then 0 else c k) • X ^ k ∧ χ ∣ E - O ∧
      (∑ k ∈ range n, c k : ℕ) = ∏ i, (1 + l i) ∧ ∀ x : ℝ, aeval x (E + O) = ∏ i, (x + l i) := by
  set p : ℤ[X] := (-1) ^ Fintype.card κ * χ.comp (-X) with hp
  have m : p.map (algebraMap ℤ ℝ) = ∏ i, (X + C (l i)) := by
    rw [hp, Polynomial.map_mul, map_comp, hχ, Polynomial.prod_comp, ← card_univ, ← prod_const,
      Polynomial.map_prod,
      ← prod_mul_distrib]
    exact prod_congr rfl fun i _ => by simp [add_comm]
  have c (k) : ((p.coeff k).toNat : ℤ) = p.coeff k := Int.toNat_of_nonneg (by
    have := w839294 hl univ k
    rwa [← m, coeff_map, eq_intCast, Int.cast_nonneg_iff] at this)
  have s : p = ∑ k ∈ range (p.natDegree + 1), (p.coeff k).toNat • X ^ k :=
    p.as_sum_range_C_mul_X_pow.trans (sum_congr rfl fun k _ => by
      rw [nsmul_eq_mul, ← C_eq_natCast, c])
  have v (x : ℝ) : aeval x p = ∏ i, (x + l i) := by
    rw [← eval_map_algebraMap, m, eval_prod]
    simp
  refine ⟨p.natDegree + 1, fun k => (p.coeff k).toNat, _, _, rfl, rfl, ?_, ?_, fun x => ?_⟩
  · refine ⟨(-1) ^ Fintype.card κ, .trans ?_ (show p.comp (-X) = _ by
      simp [hp, comp_assoc, mul_comm])⟩
    rw [← sum_sub_distrib]
    conv_rhs => rw [s, Polynomial.sum_comp]
    refine sum_congr rfl fun k _ => ?_
    rcases k.even_or_odd with e | e
    · simp [e, e.neg_pow]
    · simp [Nat.not_even_iff_odd.2 e, e.neg_pow]
  · rw [← v]
    conv_rhs => rw [s]
    simp
  · rw [← v, ← sum_add_distrib]
    conv_rhs => rw [s]
    exact congrArg _ (sum_congr rfl fun k _ => by split_ifs <;> simp)

theorem w765369 (hχ : χ.map (algebraMap ℤ ℝ) = ∏ i, (X - C (l i))) {E : ℤ[X]} {B : ℕ}
    (hE : ∀ i, 0 < aeval (l i) E ∧ aeval (l i) E ≤ B) :
    ∃ (D : ℕ) (u : ℤ[X]), 0 < D ∧ D ≤ B ^ Fintype.card κ ∧ χ ∣ E * u - D := by
  obtain ⟨a, u, -, -, e⟩ := exists_mul_add_mul_eq_C_resultant χ E
    ((natDegree_map_eq_of_injective (algebraMap ℤ ℝ).injective_int χ).symm.trans
      (congrArg natDegree hχ)).le
    E.natDegree.le_succ (.inr E.natDegree.succ_ne_zero)
  have d := (natDegree_map_le (f := algebraMap ℤ ℝ)).trans E.natDegree.le_succ
  have r := resultant_map_map χ E (∏ i, (X - C (l i))).natDegree E.natDegree.succ (algebraMap ℤ ℝ)
  rw [hχ, resultant_prod_left _ _ _ _ (by simp) d, eq_intCast] at r
  simp only [natDegree_X_sub_C, resultant_X_sub_C_left _ _ _ d, eval_map_algebraMap] at r
  generalize χ.resultant E _ _ = R at e r
  have p : 0 < R := Int.cast_pos.1 (r ▸ prod_pos fun i _ => (hE i).1)
  lift R to ℕ using p.le
  refine ⟨R, u, Int.natCast_pos.1 p, Nat.cast_le (α := ℝ).1 ?_, -a, ?_⟩
  · rw [← Int.cast_natCast, ← r, Nat.cast_pow, ← card_univ, ← prod_const]
    exact prod_le_prod₀ (fun i _ => (hE i).1.le) fun i _ => (hE i).2
  · rw [← C_eq_natCast, ← e]
    ring

end w595962
