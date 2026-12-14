import Mathlib

set_option autoImplicit false
namespace w258468.w374255
open MvPolynomial IntermediateField
variable {k L σ : Type} [Field k] [Field L]

theorem v485831 [IsAlgClosed k] (ψ : k →+* L) {b : ℕ} {a : Fin b → k} (a0 : a ≠ 0) {t : L} (h : ∑ i, ψ (a i) * t ^ (i : ℕ) = 0) : t ∈ ψ.range := by
  let _ := ψ.toAlgebra
  have al : IsAlgebraic k t := ⟨∑ i : Fin b, Polynomial.monomial i (a i), fun e => a0 (funext fun j => by
    simpa [Polynomial.coeff_monomial, Fin.val_inj] using congrArg (Polynomial.coeff · j) e), by
      simp only [map_sum, Polynomial.aeval_monomial]
      exact h⟩
  exact minpoly.mem_range_of_degree_eq_one k t (IsAlgClosed.degree_eq_one_of_irreducible k (minpoly.irreducible al.isIntegral))

theorem v751435 (ψ : k →+* L) (y : σ → k) (P : MvPolynomial σ ℤ) : ψ (aeval y P) = aeval (ψ ∘ y) P := comp_aeval_apply y ψ.toIntAlgHom P

theorem v159054 [CharZero k] [CharZero L] (ψ : k →+* L) {S : Set k} {S' : Set L} (h : Set.MapsTo ψ S S') {t : k} (a : IsAlgebraic (adjoin ℚ S) t) :
    IsAlgebraic (adjoin ℚ S') (ψ t) := by
  have m : ∀ x : adjoin ℚ S, ψ x ∈ adjoin ℚ S' := fun x =>
    (adjoin_le_iff (T := (adjoin ℚ S').comap ψ.toRatAlgHom)).2 (fun x hx => subset_adjoin ℚ S' (h hx)) x.2
  let f : adjoin ℚ S →+* adjoin ℚ S' := (ψ.comp (algebraMap (adjoin ℚ S) k)).codRestrict (adjoin ℚ S') m
  exact a.ringHom_of_comp_eq f ψ f.injective rfl

theorem v333374 (n : ℕ) : ∀ α : σ →₀ ℕ, α.degree ≤ n → ∃ w : Fin n → Option σ, ∏ j, (w j).elim 1 X = monomial α (1 : k) := by
  induction n with
  | zero =>
    intro α h
    obtain rfl := (Finsupp.degree_eq_zero_iff α).1 (Nat.le_zero.1 h)
    exact ⟨Fin.elim0, by simp⟩
  | succ n ih =>
    intro α h
    by_cases z : α = 0
    · exact ⟨fun _ => none, by simp [z]⟩
    · obtain ⟨s, hs⟩ := Finsupp.ne_iff.1 z
      obtain ⟨β, rfl⟩ := exists_add_of_le (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hs))
      rw [map_add, Finsupp.degree_single] at h
      obtain ⟨w, e⟩ := ih β (by omega)
      refine ⟨Fin.cons (some s) w, ?_⟩
      rw [Fin.prod_univ_succ, monomial_single_add, pow_one, ← e]
      rfl

variable [Fintype σ] {n : ℕ}
theorem v957260 (a : (Fin n → Option σ) → k) : (∑ w, C (a w) * ∏ j, (w j).elim 1 X : MvPolynomial σ k).totalDegree ≤ n := by
  refine totalDegree_finsetSum_le fun w _ => (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  refine (totalDegree_finsetProd _ _).trans ((Finset.sum_le_card_nsmul _ _ 1 fun j _ => ?_).trans (by simp))
  cases w j <;> simp

theorem v182749 (ψ : k →+* L) (a : (Fin n → Option σ) → k) :
    map ψ (∑ w, C (a w) * ∏ j, (w j).elim 1 X : MvPolynomial σ k) = ∑ w, C (ψ (a w)) * ∏ j, (w j).elim 1 X := by
  simp only [map_sum, map_mul, map_C, map_prod]
  refine Finset.sum_congr rfl fun w _ => congrArg _ (Finset.prod_congr rfl fun j _ => ?_)
  cases w j <;> simp

theorem rep (Q : MvPolynomial σ k) (h : Q.totalDegree ≤ n) : ∃ a : (Fin n → Option σ) → k,
    (∀ w, ∃ T ∈ Q.support.powerset, a w = ∑ α ∈ T, Q.coeff α) ∧ Q = ∑ w, C (a w) * ∏ j, (w j).elim 1 X := by
  classical
  have : ∀ α ∈ Q.support, ∃ w : Fin n → Option σ, ∏ j, (w j).elim 1 X = monomial α (1 : k) := fun α m => v333374 n α ((le_totalDegree m).trans h)
  choose! wd e using this
  refine ⟨fun w => ∑ α ∈ Q.support with wd α = w, Q.coeff α, fun w => ⟨_, Finset.mem_powerset.2 (Finset.filter_subset _ _), rfl⟩, ?_⟩
  refine Q.as_sum.trans ((Finset.sum_fiberwise _ wd _).symm.trans (Finset.sum_congr rfl fun w _ => ?_))
  rw [map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun α m => ?_
  obtain ⟨m', rfl⟩ := Finset.mem_filter.1 m
  rw [e α m', C_mul_monomial, mul_one]
end w258468.w374255
