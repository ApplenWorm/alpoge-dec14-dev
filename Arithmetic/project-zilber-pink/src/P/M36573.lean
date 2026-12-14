import Mathlib

set_option autoImplicit false
noncomputable section
namespace w399838.B.w938593
open Matrix MvPolynomial Set

variable {κ : Type} [Fintype κ] {P : MvPolynomial κ ℂ} {k d : ℕ} {x : κ → ℂ} (S : Matrix (Fin d) κ ℂ)
theorem w481299 (h : P.IsHomogeneous k) (s : ℂ) (x : κ → ℂ) : eval (s • x) P = s ^ k * eval x P := by
  rw [eval_eq', eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d m => ?_
  have : d.degree = k := by_contra fun e => mem_support_iff.1 m (h.coeff_eq_zero e)
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, ← Finsupp.degree_eq_sum, this]
  ring
theorem v926915 : (∀ s : ℂ, s ≠ 0 → eval (s • x) P = 0) ↔ ∀ k, eval x (homogeneousComponent k P) = 0 := by
  have e : ∀ s : ℂ, eval (s • x) P = ∑ j ∈ Finset.range (P.totalDegree + 1), eval x (homogeneousComponent j P) * s ^ j := fun s => by
    conv_lhs => rw [← sum_homogeneousComponent P, map_sum]
    exact Finset.sum_congr rfl fun j _ => (w481299 (homogeneousComponent_isHomogeneous j P) s x).trans (mul_comm _ _)
  refine ⟨fun h k => ?_, fun h s _ => by simp [e, h]⟩
  have := congrArg (·.coeff k) (Polynomial.eq_zero_of_infinite_isRoot (∑ j ∈ Finset.range (P.totalDegree + 1),
    Polynomial.C (eval x (homogeneousComponent j P)) * Polynomial.X ^ j) ((finite_singleton (0 : ℂ)).infinite_compl.mono fun s m => by
      simpa [Polynomial.eval_finsetSum, e] using h s m))
  by_cases l : k ∈ Finset.range (P.totalDegree + 1)
  · simpa [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow, l] using this
  · rw [homogeneousComponent_eq_zero k P (by simpa [Nat.lt_succ_iff] using l), map_zero]
def v957874 : MvPolynomial (Fin d) ℂ →+* MvPolynomial κ ℂ := eval₂Hom C fun i => ∑ j, C (S i j) * X j
theorem w346803 (x : κ → ℂ) : (eval x).comp (v957874 S) = eval (S *ᵥ x) :=
  ringHom_ext (fun _ => by simp [v957874]) fun i => by simp [v957874, mulVec, dotProduct]
theorem w033956 {P : MvPolynomial (Fin d) ℂ} (h : P.IsHomogeneous k) : (v957874 S P).IsHomogeneous k :=
  one_mul k ▸ h.eval₂ _ _ (isHomogeneous_C κ) fun _ => .sum _ _ _ fun _ _ => isHomogeneous_C_mul_X _ _
theorem v133105 {Y : Set (κ → ℂ)} {Q : κ → Polynomial (MvPolynomial (Fin d) ℂ)} (w097175 : ∀ c, (Q c).Monic)
    (z : ∀ c, ∀ y ∈ Y, eval y (((Q c).map (v957874 S)).eval (X c)) = 0) (F) :
    ∃ q : Polynomial _, q.coeff 0 ≠ 0 ∧ ∀ y ∈ Y, eval y F ≠ 0 → eval y ((q.map (v957874 S)).eval F) = 0 := by
  obtain ⟨φ, h⟩ : ∃ φ : MvPolynomial κ ℂ →+* Y → ℂ, ∀ P y, φ P y = eval y.1 P := ⟨RingHom.pi fun y => eval y.1, fun _ _ => rfl⟩
  obtain ⟨p, w097175, e⟩ : (φ.comp (v957874 S)).IsIntegralElem (φ F) := by
    induction F using MvPolynomial.induction_on with
    | C a => rw [← show v957874 S (C a) = C a from eval₂Hom_C _ _ a]; exact RingHom.isIntegralElem_map (φ.comp (v957874 S))
    | add _ _ a b => rw [map_add]; exact a.add _ b
    | mul_X _ c a =>
      rw [map_mul]
      refine a.mul _ ⟨Q c, w097175 c, ?_⟩
      rw [← Polynomial.eval₂_map, Polynomial.eval₂_hom]
      exact funext fun y => (h _ y).trans (z c _ y.2)
  obtain ⟨q, e', n⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd p w097175.ne_zero 0
  rw [map_zero, sub_zero] at e' n
  rw [e', Polynomial.eval₂_mul, Polynomial.eval₂_X_pow, ← Polynomial.eval₂_map, Polynomial.eval₂_hom] at e
  refine ⟨q, mt Polynomial.X_dvd_iff.2 n, fun y m o => ?_⟩
  have := congrFun e ⟨y, m⟩
  rw [Pi.mul_apply, Pi.pow_apply, h, h] at this
  exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ o)
omit [Fintype κ]
def w954675 (r b : ℕ) (Q : Polynomial (MvPolynomial κ ℂ)) : Prop := Q.natDegree ≤ r ∧ ∀ j, (Q.coeff j).IsHomogeneous ((r - j) * b)
theorem w954675.v964276 {r b Q} (h : w954675 (κ := κ) (r + 1) b Q) : w954675 r b Q.divX :=
  ⟨Q.natDegree_divX_eq_natDegree_tsub_one.trans_le (Nat.sub_le_of_le_add h.1), fun j => by
    rw [Polynomial.coeff_divX, ← Nat.add_sub_add_right r 1 j]; exact h.2 _⟩
theorem w485833 (Q : Polynomial (MvPolynomial κ ℂ)) (t : ℂ) : Q.eval₂ (eval x) t = t * Q.divX.eval₂ (eval x) t + eval x (Q.coeff 0) := by
  conv_lhs => rw [← Q.X_mul_divX_add, Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_X, Polynomial.eval₂_C]

end w399838.B.w938593
