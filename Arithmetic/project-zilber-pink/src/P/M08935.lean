import Mathlib

set_option autoImplicit false
noncomputable section
namespace w581521.w011635
open Matrix Finset
open scoped Pointwise

theorem w006465 {A : Type} [Ring A] [Algebra ℚ A] [FiniteDimensional ℚ A] (S : Set A) {N : ℕ} (l : Module.finrank ℚ A ≤ N) :
    (Algebra.adjoin ℚ S).toSubmodule ≤ Submodule.span ℚ (insert 1 S ^ N) := fun x p => by
  have o : (1 : A) ∈ insert 1 S := .inl rfl
  have lt : ∀ j, ¬ Submodule.span ℚ (insert 1 S ^ (j + 1)) ≤ Submodule.span ℚ (insert 1 S ^ j) → _ < _ := fun j h =>
    Submodule.finrank_lt_finrank_of_lt (lt_of_le_not_ge (Submodule.span_mono (Set.pow_subset_pow_right o j.le_succ)) h)
  have k : ∀ j, Submodule.span ℚ (insert 1 S ^ (j + 1)) ≤ Submodule.span ℚ (insert 1 S ^ j) ∨
      j < Module.finrank ℚ (Submodule.span ℚ (insert 1 S ^ (j + 1))) := fun j => by
    induction j with
    | zero => exact or_iff_not_imp_left.2 fun h => Nat.zero_lt_of_lt (lt 0 h)
    | succ j i =>
      refine or_iff_not_imp_left.2 fun h => Nat.lt_of_le_of_lt (i.resolve_left fun r => h ?_) (lt _ h)
      have := mul_le_mul' (le_refl (Submodule.span ℚ (insert 1 S))) r
      rwa [Submodule.span_mul_span, Submodule.span_mul_span, ← pow_succ', ← pow_succ'] at this
  have e := (k N).resolve_right ((Submodule.finrank_le _).trans l).not_gt
  rw [pow_succ', ← Submodule.span_mul_span] at e
  suffices ∀ y ∈ Submodule.span ℚ (insert 1 S ^ N), x * y ∈ Submodule.span ℚ (insert 1 S ^ N) from
    mul_one x ▸ this 1 (Submodule.subset_span (Set.one_mem_pow o))
  induction p using Algebra.adjoin_induction with
  | mem _ p => exact fun y r => e (Submodule.mul_mem_mul (Submodule.subset_span (.inr p)) r)
  | algebraMap c => exact fun y r => Algebra.smul_def c y ▸ Submodule.smul_mem _ c r
  | add a b _ _ u v => exact fun y r => add_mul a b y ▸ add_mem (u y r) (v y r)
  | mul a b _ _ u v => exact fun y r => mul_assoc a b y ▸ u _ (v y r)
theorem w077945 {A : Type} [Monoid A] {T : Set A} {P : ℕ → A → Prop} (o : P 0 1) (m : ∀ j x, ∀ s ∈ T, P j x → P (j + 1) (x * s)) (j : ℕ) :
    ∀ x ∈ T ^ j, P j x := by
  induction j with
  | zero => rintro _ rfl; exact o
  | succ j i => rintro _ ⟨x, p, s, r, rfl⟩; exact m j x s r (i x p)
theorem w306437 {C : ℕ} {q : ℚ} (h : q.den ≤ C) : ∃ z : ℤ, C.factorial • q = z := by
  obtain ⟨k, e⟩ := Nat.dvd_factorial q.den_pos h
  exact ⟨k * q.num, by rw [e, nsmul_eq_mul]; push_cast; rw [← Rat.den_mul_eq_num]; ring⟩
theorem w624509 {σ : Type} {P : MvPolynomial σ ℚ} {C : ℕ} (h : ∀ m, (P.coeff m).den ≤ C) (Z : Type) [CommRing Z] [Algebra ℚ Z] (O : Subring Z)
    (L : ℕ) (x y : σ → Z) (k : ∀ i, x i ∈ O ∧ y i ∈ O) : C.factorial • P.aeval x ∈ O ∧
      ∃ t ∈ O, C.factorial • P.aeval (x + L • y) = C.factorial • P.aeval x + L • t := by
  obtain ⟨Q, e⟩ : ∃ Q : MvPolynomial σ ℤ, ∀ x : σ → Z, C.factorial • P.aeval x = Q.aeval x := by
    choose z hz using fun m => w306437 (h m)
    refine ⟨∑ m ∈ P.support, MvPolynomial.monomial m (z m), fun x => ?_⟩
    conv_lhs => rw [P.as_sum]
    simp only [map_sum, smul_sum, MvPolynomial.aeval_monomial, ← smul_mul_assoc, ← map_nsmul, hz, map_intCast, eq_intCast]
  simp only [e]
  clear e
  induction Q using MvPolynomial.induction_on with
  | C c => exact ⟨by simp, 0, zero_mem _, by simp⟩
  | add p q u v =>
    obtain ⟨a, t, m, e⟩ := u
    obtain ⟨a', t', m', e'⟩ := v
    exact ⟨map_add (MvPolynomial.aeval x) p q ▸ add_mem a a', _, add_mem m m', by rw [map_add, map_add, e, e', smul_add]; abel⟩
  | mul_X p i u =>
    obtain ⟨a, t, m, e⟩ := u
    refine ⟨?_, _, add_mem (mul_mem a (k i).2) (mul_mem m (add_mem (k i).1 (nsmul_mem (k i).2 L))), ?_⟩
    · simpa only [map_mul, MvPolynomial.aeval_X] using mul_mem a (k i).1
    simp only [map_mul, MvPolynomial.aeval_X, Pi.add_apply, Pi.smul_apply, e, nsmul_eq_mul L (_ : Z)]
    ring
theorem w279112 {n m C : ℕ} {x : Matrix (Fin n) (Fin n) ℚ} (h : ∀ i j, |x i j| ≤ C) (X : Matrix (Fin m) (Fin m) ℚ)
    (e : x.charpoly.aeval X = 0) : X.trace ≤ m * (n * C : ℕ) := by
  refine Rat.cast_le (K := ℝ).1 ?_
  have := congrArg Complex.reAddGroupHom (trace_eq_sum_roots_charpoly ((Algebra.ofId ℚ ℂ).mapMatrix X))
  rw [show ((Algebra.ofId ℚ ℂ).mapMatrix X).trace = X.trace by simp [trace], map_multiset_sum] at this
  refine (show (X.trace : ℝ) = _ from this).trans_le ((Multiset.sum_le_card_nsmul _ (n * C : ℝ) ?_).trans ?_)
  · refine Multiset.forall_mem_map_iff.2 fun μ a => (Complex.re_le_norm μ).trans ?_
    have := spectrum.subset_polynomial_aeval _ (x.charpoly.map (algebraMap ℚ ℂ))
      ⟨μ, mem_spectrum_iff_isRoot_charpoly.2 (Polynomial.isRoot_of_mem_roots a), rfl⟩
    rw [Polynomial.aeval_map_algebraMap, Polynomial.aeval_algHom_apply, e, map_zero, spectrum.mem_iff, sub_zero, ← charpoly_map] at this
    obtain ⟨k, r⟩ := eigenvalue_mem_ball (A := x.map (algebraMap ℚ ℂ)) (μ := μ) (Module.End.hasEigenvalue_iff_mem_spectrum.2
      (spectrum_toLin' (x.map (algebraMap ℚ ℂ)) ▸ mem_spectrum_iff_isRoot_charpoly.2 (by_contra fun c => this ((Ne.isUnit c).map _))))
    refine (norm_le_of_mem_closedBall r).trans ((add_sum_erase univ (fun j => ‖x.map (algebraMap ℚ ℂ) k j‖) (mem_univ k)).trans_le
      ((sum_le_card_nsmul _ _ (C : ℝ) fun j _ => ?_).trans_eq (by simp)))
    exact (Complex.norm_ratCast _).trans_le (by exact_mod_cast h k j)
  rw [Multiset.card_map, nsmul_eq_mul]
  push_cast
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 ((Polynomial.card_roots' _).trans_eq (by simp))) (by positivity)

end w581521.w011635
