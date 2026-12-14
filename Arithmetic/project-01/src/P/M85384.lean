import Mathlib
set_option autoImplicit false

namespace w341306.w544509
theorem v779970 {k A : Type} [Field k] [Algebra k ℂ] [CommRing A] [IsDomain A] [Algebra k A] [Algebra.FiniteType k A] {b : A} (h : b ≠ 0) :
    ∃ φ : A →ₐ[k] ℂ, φ b ≠ 0 := by
  have : IsJacobsonRing A := isJacobsonRing_of_finiteType (A := k)
  have j : b ∉ (⊥ : Ideal A).jacobson := by rwa [IsJacobsonRing.out this Ideal.isRadical_bot, Ideal.mem_bot]
  obtain ⟨I, n⟩ := not_forall.1 (mt Ideal.mem_sInf.2 j)
  obtain ⟨⟨-, m⟩, n⟩ := Classical.not_imp.1 n
  let _ := Ideal.Quotient.field I
  have := finite_of_finite_type_of_isJacobsonRing k (A ⧸ I)
  exact ⟨(IsAlgClosed.lift : A ⧸ I →ₐ[k] ℂ).comp (Ideal.Quotient.mkₐ k I),
    (map_ne_zero (IsAlgClosed.lift : A ⧸ I →ₐ[k] ℂ)).2 (mt Ideal.Quotient.eq_zero_iff_mem.1 n)⟩
theorem v814383 {k E ι : Type} [Field k] [Field E] [Algebra k E] [Finite ι] [Nonempty ι] (O : ValuationSubring E) (o : ∀ a : k, algebraMap k E a ∈ O)
    (z : ι → E) : ∃ i, ∀ y ∈ Submodule.span k (Set.range z), O.valuation y ≤ O.valuation (z i) := by
  obtain ⟨i, h⟩ := Finite.exists_max fun i => O.valuation (z i)
  refine ⟨i, fun y m => ?_⟩
  induction m using Submodule.span_induction with
  | mem x m => obtain ⟨j, rfl⟩ := m; exact h j
  | zero => simp
  | add x y _ _ p q => exact O.valuation.map_add_le p q
  | smul c x _ p =>
    rw [Algebra.smul_def, map_mul]
    exact (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 (o c))).trans p
theorem v189870 {E : Type} [Field E] {p : ℕ} {ζ : Fin (p + 1) → E} (h : ζ 0 ≠ 0) (j : Fin (p + 1)) :
    (Fin.cons 1 fun i : Fin p => ζ i.succ / ζ 0 : Fin (p + 1) → E) j = ζ j / ζ 0 :=
  Fin.cases (div_self h).symm (fun _ => rfl) j
theorem v193183 {p : ℕ} {d y : ℂ} {B : ℝ} {ξ : Fin p → ℂ} (h : d ≠ 0)
    (l : ‖d * y‖ ^ 2 ≤ B * ∑ j, ‖d * (Fin.cons 1 ξ : Fin (p + 1) → ℂ) j‖ ^ 2) : ‖y‖ ^ 2 ≤ B * (1 + ∑ i, ‖ξ i‖ ^ 2) := by
  simp only [norm_mul, mul_pow, ← Finset.mul_sum, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, norm_one, one_pow] at l
  exact le_of_mul_le_mul_left (l.trans_eq (by ring)) (pow_pos (norm_pos_iff.2 h) 2)
theorem bound {ι κ : Type} [Fintype ι] [Fintype κ] {W n B : ℝ} {g c : ℂ} {x X : ι → ℂ} {z : κ → ℂ} {D : κ → ℝ} {o : ι} (w492572 : 0 < W) (w586492 : g ≠ 0)
    (n0 : 0 ≤ n) (x0 : x o ≠ 0) (e : ∀ b, g * x b = X b * c) (h : W * ∑ b, ‖X b‖ ^ 2 ≤ B * ∑ i, ‖z i‖ ^ 2) (d : ∀ i, ‖z i * c‖ ^ 2 ≤ D i * (1 + n)) :
    Real.log (W * ‖g‖ ^ 2) ≤ |B| * ∑ i, D i + Real.log (1 + n) - Real.log (∑ b, ‖x b‖ ^ 2) := by
  have N : 0 < ∑ b, ‖x b‖ ^ 2 := Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨o, Finset.mem_univ _, pow_pos (norm_pos_iff.2 x0) 2⟩
  have G : 0 < W * ‖g‖ ^ 2 := mul_pos w492572 (pow_pos (norm_pos_iff.2 w586492) 2)
  have p : 0 < 1 + n := by linarith
  have u : ‖g‖ ^ 2 * ∑ b, ‖x b‖ ^ 2 = (∑ b, ‖X b‖ ^ 2) * ‖c‖ ^ 2 := by
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun b _ => by rw [← mul_pow, ← norm_mul, e, norm_mul, mul_pow]
  have v : (∑ i, ‖z i‖ ^ 2) * ‖c‖ ^ 2 ≤ (∑ i, D i) * (1 + n) := by
    rw [Finset.sum_mul, Finset.sum_mul]
    exact Finset.sum_le_sum fun i _ => by rw [← mul_pow, ← norm_mul]; exact d i
  rw [le_sub_iff_add_le, ← Real.log_mul G.ne' N.ne', Real.log_le_iff_le_exp (mul_pos G N), Real.exp_add, Real.exp_log p, mul_assoc, u, ← mul_assoc]
  refine (mul_le_mul_of_nonneg_right (h.trans (mul_le_mul_of_nonneg_right (le_abs_self B) (Finset.sum_nonneg fun _ _ => sq_nonneg _))) (sq_nonneg _)).trans ?_
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_left v (abs_nonneg B)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (|B| * ∑ i, D i)]) p.le
end w341306.w544509
