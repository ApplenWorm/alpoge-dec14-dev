import Mathlib
set_option autoImplicit false
noncomputable section
namespace w258468.w949994.W
open Set
variable {K σ : Type} [Field K] [Fintype σ] [DecidableEq σ] (O : ValuationSubring K)

theorem w803168 (M : Matrix σ σ K) (γ : σ → O.ValueGroup) (h : ∀ a b, O.valuation (M a b) ≤ γ b) : O.valuation M.det ≤ ∏ b, γ b := by
  rw [Matrix.det_apply']
  refine O.valuation.map_sum_le fun π _ => ?_
  rw [map_mul, map_prod]
  exact (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 (intCast_mem O _))).trans (Finset.prod_le_prod' fun b _ => h _ b)

theorem w834566 (M : Matrix σ σ K) (h u : σ → K) (i : σ) (hu : ∀ b, u b ∈ O) (H : ∀ a b, O.valuation (h a * M a b) ≤ O.valuation (u b)) :
    O.valuation ((∏ a, h a) * M.det) ≤ O.valuation (u i) := by
  rw [← Matrix.det_mul_column]
  refine (w803168 O _ _ H).trans ?_
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  exact mul_le_of_le_one_right' (Finset.prod_le_one' fun b _ => (O.valuation_le_one_iff _).2 (hu b))

variable {O} {g P J w β : K} {m N : ℕ} {t : O.ValueGroup}

theorem w269440 {a b : K} (w277002 : b ≠ 0) : a / b ∈ O ↔ O.valuation a ≤ O.valuation b := by
  rw [← O.valuation_le_one_iff, map_div₀, div_le_one₀ ((Valuation.pos_iff _).2 w277002)]

theorem v873229 (w847787 : J ≠ 0) (w564077 : β ≠ 0) (h : O.valuation g ≤ 1 * O.valuation (J * w) ^ m) (h' : O.valuation (P * w) ≤ t) (h'' : t ^ N ≤ O.valuation β) :
    (g * (P / J) ^ m) ^ N / β ^ m ∈ O := by
  rw [w269440 (pow_ne_zero _ w564077), map_pow, map_pow]
  refine (pow_le_pow_left₀ zero_le (b := t ^ m) ?_ N).trans (pow_right_comm t m N ▸ pow_le_pow_left₀ zero_le h'' m)
  rw [map_mul, map_pow]
  refine (mul_le_mul_left h _).trans ?_
  rw [one_mul, ← mul_pow, ← map_mul, show J * w * (P / J) = P * w by field_simp]
  exact pow_le_pow_left₀ zero_le h' m

theorem v310244 (w847787 : J ≠ 0) (P0 : P ≠ 0) (w564077 : β ≠ 0) (w314287 : N ≠ 0) (h : (g * (P / J) ^ m) ^ N / β ^ m ∈ O) (h' : O.valuation β ≤ t ^ N)
    (h'' : O.valuation J * t ≤ O.valuation (w * P)) : O.valuation g ≤ 1 * O.valuation w ^ m := by
  rw [w269440 (pow_ne_zero _ w564077), map_pow, map_pow] at h
  have a := (pow_le_pow_iff_left₀ zero_le zero_le w314287).1 (h.trans ((pow_le_pow_left₀ zero_le h' m).trans_eq (pow_right_comm t N m)))
  rw [show g = g * (P / J) ^ m * (J / P) ^ m by rw [mul_assoc, ← mul_pow, div_mul_div_cancel₀ w847787, div_self P0, one_pow, mul_one], map_mul, map_pow, one_mul]
  refine (mul_le_mul_left a _).trans ?_
  rw [← mul_pow]
  refine pow_le_pow_left₀ zero_le ?_ m
  rwa [map_div₀, ← mul_div_assoc, div_le_iff₀ ((Valuation.pos_iff _).2 P0), ← map_mul, mul_comm]

theorem v585129 {k : Type} [Field k] [Algebra k K] {s : ℕ} (h : ¬ AlgebraicIndependent k ![(1 : K)] → ∃ A ≠ (0 : MvPolynomial (Fin 1) k), A.totalDegree ≤ s ∧
    MvPolynomial.aeval ![(1 : K)] A = 0) : s ≠ 0 := fun z => by
  obtain ⟨A, w160042, d, e⟩ := h fun a => algebraicIndependent_iff_transcendental.1 a isAlgebraic_one
  rw [MvPolynomial.totalDegree_eq_zero_iff_eq_C.1 (Nat.le_zero.1 (d.trans_eq z))] at w160042 e
  rw [MvPolynomial.aeval_C, map_eq_zero] at e
  exact w160042 (by rw [e, map_zero])

open MvPolynomial in
theorem w215508 {k : Type} [Field k] [Algebra k K] (o : ∀ c, algebraMap k K c ∈ O) {u : σ → K} {i : σ} (b : IsTranscendenceBasis k u) (hu : ∀ j, u j ∈ O)
    (h : ∀ P : MvPolynomial σ k, P ≠ 0 → i ∉ P.vars → O.valuation (aeval u P) = 1) (w564077 : β ≠ 0) (l : O.valuation β < 1) : IsTranscendenceBasis k (Function.update u i β) ∧
      O.valuation (Function.update u i β i) < 1 ∧ ∀ P : MvPolynomial σ k, P ≠ 0 → i ∉ P.vars → O.valuation (aeval (Function.update u i β) P) = 1 := by
  have h' : ∀ P : MvPolynomial σ k, P ≠ 0 → i ∉ P.vars → O.valuation (aeval (Function.update u i β) P) = 1 := fun P P0 n => by
    rw [← h P P0 n]
    exact congrArg _ (eval₂Hom_congr' rfl (fun j m _ => Function.update_of_ne (ne_of_mem_of_not_mem m n) _ _) rfl)
  refine ⟨AlgebraicIndependent.isTranscendenceBasis_of_lift_trdeg_le_of_finite (algebraicIndependent_iff.2 fun P z => by_contra fun P0 => ?_) b.lift_cardinalMk_eq_trdeg.ge,
    by rwa [Function.update_self], h'⟩
  obtain ⟨r, Q, n, rfl⟩ := WfDvdMonoid.max_power_factor' (x := X i) P0 fun a => by simpa using a.map (eval 0)
  rw [map_mul, map_pow, aeval_X, Function.update_self, mul_eq_zero, or_iff_right (pow_ne_zero _ w564077), ← divMonomial_add_modMonomial_single Q i, map_add, map_mul, aeval_X,
    Function.update_self, add_eq_zero_iff_neg_eq] at z
  have a := h' _ (mt X_dvd_iff_modMonomial_eq_zero.2 n) fun m => by
    obtain ⟨d, a, c⟩ := (mem_vars i).1 m
    exact mem_support_iff.1 a (coeff_modMonomial_of_le Q (Finsupp.single_le_iff.2 (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 c))))
  rw [← z, Valuation.map_neg, map_mul] at a
  refine ((mul_le_of_le_one_right' ((O.valuation_le_one_iff _).2 (eval₂_mem (fun _ _ => o _) fun j => ?_))).trans_lt l).ne a
  by_cases e : j = i
  · rw [e, Function.update_self]
    exact (O.valuation_le_one_iff _).1 l.le
  · rw [Function.update_of_ne e]
    exact hu j

theorem v784864 {k : Type} [Field k] [Algebra k K] {ι : Type} {h : ι → K} (b : IsTranscendenceBasis k h) {A : Set K} (s : ∀ i, h i ∈ A) :
    Algebra.IsAlgebraic (IntermediateField.adjoin k A) K := IntermediateField.isAlgebraic_adjoin_iff_top.2
  ⟨fun y => (b.isAlgebraic.1 y).tower_top_of_subalgebra_le (Algebra.adjoin_mono (range_subset_iff.2 s))⟩

end w258468.w949994.W
