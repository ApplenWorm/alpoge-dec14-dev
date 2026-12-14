import Mathlib

set_option autoImplicit false

open MvPolynomial NumberField Module

namespace w675311.E.w047685

theorem w225675 {K : Type} [Field K] [NumberField K] {x : 𝓞 K} (x0 : x ≠ 0) {B : ℝ} (h : ∀ ι : K →+* ℂ, ‖ι x‖ ≤ B) :
    ∃ D : ℕ, 0 < D ∧ (D : ℝ) ≤ B ^ finrank ℚ K ∧ x ∣ D := by
  refine ⟨Ideal.absNorm (Ideal.span {x}), Nat.pos_of_ne_zero fun e => x0 (Ideal.span_singleton_eq_bot.1 (Ideal.absNorm_eq_zero_iff.1 e)), ?_,
    Ideal.mem_span_singleton.1 (Ideal.absNorm_mem _)⟩
  rw [Ideal.absNorm_span_singleton, Nat.cast_natAbs, ← Rat.cast_intCast, Int.cast_abs, Algebra.coe_norm_int, ← InfinitePlace.prod_eq_abs_norm,
    ← InfinitePlace.sum_mult_eq, ← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_le_prod₀ (fun w _ => by positivity) fun w _ => pow_le_pow_left₀ (by positivity) ((w.norm_embedding_eq _).symm.trans_le (h _)) _

theorem w161593 {ι : Type} {z : ι → ℂ} {H : ℝ} (H1 : 1 ≤ H) (h : ∀ i, ‖z i‖ ≤ H) {P : MvPolynomial ι ℤ} {k m : ℕ} (d : P.totalDegree ≤ k)
    (c : ∑ α ∈ P.support, (P.coeff α).natAbs ≤ m) : ‖aeval z P‖ ≤ m * H ^ k := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (Nat.cast_le.2 c) (by positivity))
  rw [aeval_def, eval₂_eq, Nat.cast_sum, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun α m => ?_)
  rw [norm_mul, eq_intCast, Complex.norm_intCast, Nat.cast_natAbs, Int.cast_abs, norm_prod]
  refine mul_le_mul_of_nonneg_left (le_trans ?_ (pow_le_pow_right₀ H1 ((le_totalDegree m).trans d))) (abs_nonneg _)
  rw [Finsupp.sum, ← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) fun i _ => (norm_pow _ _).trans_le (pow_le_pow_left₀ (norm_nonneg _) (h i) _)

theorem v758983 {K V J : Type} [Field K] [AddCommGroup V] [Module K V] [Finite J] (t : J → V) {n : ℕ} (h : finrank K (Submodule.span K (Set.range t)) ≤ n) :
    ∃ g : Fin n → V, (∀ j, g j = 0 ∨ g j ∈ Set.range t) ∧ ∀ β, t β ∈ Submodule.span K (Set.range g) := by
  have := Module.Finite.span_of_finite K (Set.finite_range t)
  obtain ⟨f, f1, f2, -⟩ := Submodule.exists_fun_fin_finrank_span_eq K (Set.range t)
  refine ⟨fun j => if c : j.1 < _ then f ⟨j, c⟩ else 0, fun j => ?_, fun β => Submodule.span_mono ?_ (f2.ge (Submodule.subset_span ⟨β, rfl⟩))⟩
  · beta_reduce
    split_ifs
    exacts [.inr (f1 _), .inl rfl]
  · exact Set.range_subset_iff.2 fun i => ⟨i.castLE h, dif_pos i.2⟩

theorem lift {σ A B : Type} [CommRing A] [CommRing B] (f : A →+* B) {p : MvPolynomial σ B} (h : ∀ α, p.coeff α ∈ Set.range f) : ∃ q, map f q = p := by
  choose c hc using h
  exact ⟨∑ α ∈ p.support, monomial α (c α), by simp only [map_sum, map_monomial, hc, ← as_sum]⟩

theorem card {ι : Type} [Fintype ι] [DecidableEq ι] (m : ℕ) : (Finset.finsuppAntidiag (Finset.univ : Finset ι) m).card ≤ 2 ^ (Fintype.card ι + m) := by
  rw [Finset.card_finsuppAntidiag_nat_eq_choose]
  exact (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right two_pos (Nat.sub_le _ _))

end w675311.E.w047685
