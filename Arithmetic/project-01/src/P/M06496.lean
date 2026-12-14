import Mathlib
set_option autoImplicit false

namespace w675311.D.w318923
open Matrix Finset Equiv
variable {k K : Type} [Field k] [Field K] [Algebra k K] {p q : ℕ}

theorem w549605 (M : Matrix (Fin p) (Fin q) K) (N : Matrix (Fin q) (Fin p) K) : (M * N).det = ∑ I : Fin p → Fin q, (M.submatrix id I).det * ∏ b, N (I b) b := by
  simp only [det_apply', mul_apply, prod_univ_sum, mul_sum, Fintype.piFinset_univ, sum_mul, submatrix_apply, id, prod_mul_distrib, mul_assoc]
  rw [sum_comm]
theorem w984926 (M : Matrix (Fin p) (Fin q) K) (N : Matrix (Fin q) (Fin p) K) :
    ∑ I : Fin p → Fin q, (M.submatrix id I).det * (N.submatrix I id).det = (Fintype.card (Perm (Fin p)) : K) * (M * N).det := by
  rw [← nsmul_eq_mul, ← card_univ, ← sum_const, sum_congr rfl fun I _ => by rw [det_apply' (N.submatrix I id), mul_sum], sum_comm]
  refine sum_congr rfl fun σ _ => ?_
  rw [w549605]
  refine Fintype.sum_equiv (arrowCongr σ.symm (Equiv.refl _)) _ _ fun I => ?_
  show _ = ((M.submatrix id I).submatrix id σ).det * ∏ b, N (I (σ b)) b
  rw [det_permute', mul_left_comm, mul_assoc]
  rfl
theorem v558972 (O : ValuationSubring K) (x : K) : x ∉ O ↔ x ≠ 0 ∧ O.valuation x⁻¹ < 1 := by
  rw [← O.valuation_le_one_iff, not_le, map_inv₀]
  constructor
  · exact fun h => ⟨fun z => by rw [z, map_zero] at h; exact not_lt_zero h, (inv_lt_one₀ (zero_lt_one.trans h)).2 h⟩
  · exact fun h => (inv_lt_one₀ (O.valuation.pos_iff.2 h.1)).1 h.2
theorem v482476 (O : ValuationSubring K) (x : K) : O.valuation x = 1 ↔ x ≠ 0 ∧ x ∈ O ∧ x⁻¹ ∈ O := by
  constructor
  · exact fun h => ⟨fun z => by rw [z, map_zero] at h; exact zero_ne_one h, (O.valuation_le_one_iff x).1 h.le, (O.valuation_le_one_iff _).1 (by rw [map_inv₀, h, inv_one])⟩
  · exact fun h => le_antisymm ((O.valuation_le_one_iff x).2 h.2.1) (not_lt.1 fun l => (v558972 O x⁻¹).2 ⟨inv_ne_zero h.1, by rwa [inv_inv]⟩ h.2.2)
theorem w641148 [CharZero k] (O : ValuationSubring K) (o : ∀ a : k, algebraMap k K a ∈ O) (M : Matrix (Fin p) (Fin q) K) (N : Matrix (Fin q) (Fin p) K) (h : M * N = 1) (ρ : K)
    (l : ∀ I, O.valuation (M.submatrix id I).det ≤ O.valuation ρ) : ∃ I : Fin p → Fin q, (N.submatrix I id).det ≠ 0 ∧
      ∀ (m : ℕ) s, s * ρ ^ m ∈ O → s / (N.submatrix I id).det ^ m ∈ O := by
  obtain ⟨I, hI⟩ : ∃ I : Fin p → Fin q, ¬ O.valuation (ρ * (N.submatrix I id).det) < 1 := by
    by_contra! c
    have s := O.valuation.map_sum_lt (s := univ) (f := fun I : Fin p → Fin q => (M.submatrix id I).det * (N.submatrix I id).det) one_ne_zero fun I _ =>
      lt_of_le_of_lt (by rw [map_mul, map_mul]; exact mul_le_mul' (l I) le_rfl) (c I)
    rw [w984926, h, det_one, mul_one, ← map_natCast (algebraMap k K)] at s
    refine s.ne ((v482476 O _).2 ⟨(map_ne_zero _).2 (Nat.cast_ne_zero.2 Fintype.card_ne_zero), o _, ?_⟩)
    rw [← map_inv₀]
    exact o _
  have n : ρ * (N.submatrix I id).det ≠ 0 := fun z => hI (by rw [z, map_zero]; exact zero_lt_one)
  have i : (ρ * (N.submatrix I id).det)⁻¹ ∈ O := by_contra fun c => hI (by simpa only [inv_inv] using ((v558972 O _).1 c).2)
  refine ⟨I, right_ne_zero_of_mul n, fun m s hs => ?_⟩
  have := mul_mem hs (pow_mem i m)
  rwa [mul_assoc, ← mul_pow, mul_inv, mul_inv_cancel_left₀ (left_ne_zero_of_mul n), inv_pow, ← div_eq_mul_inv] at this
theorem v072991 (τ : Fin p → K) (h : AlgebraicIndependent k τ) :
    IsTranscendenceBasis k fun i => (⟨τ i, IntermediateField.subset_adjoin k _ ⟨i, rfl⟩⟩ : IntermediateField.adjoin k (Set.range τ)) := by
  obtain ⟨u, hu⟩ : ∃ u, u = fun i => (⟨τ i, IntermediateField.subset_adjoin k _ ⟨i, rfl⟩⟩ : IntermediateField.adjoin k (Set.range τ)) := ⟨_, rfl⟩
  have e : ∀ i, (u i : K) = τ i := fun i => by rw [hu]
  rw [← hu]
  have a : AlgebraicIndependent k u := AlgebraicIndependent.of_comp (IntermediateField.adjoin k (Set.range τ)).val (by rw [hu]; exact h)
  have l : IntermediateField.adjoin k (Set.range τ) ≤ (IntermediateField.adjoin k (Set.range u)).map (IntermediateField.adjoin k (Set.range τ)).val :=
    IntermediateField.adjoin_le_iff.2 (Set.range_subset_iff.2 fun i => ⟨u i, IntermediateField.subset_adjoin k _ ⟨i, rfl⟩, e i⟩)
  refine a.isTranscendenceBasis_iff_isAlgebraic.2 (IntermediateField.isAlgebraic_adjoin_iff_top.1 ⟨fun x => ?_⟩)
  obtain ⟨z, m, w⟩ := l x.2
  exact (Subtype.ext w : z = x) ▸ isAlgebraic_algebraMap (⟨z, m⟩ : IntermediateField.adjoin k (Set.range u))
theorem v784864 (L : IntermediateField k K) {f : K} (h : ∀ O : ValuationSubring K, (∀ y ∈ L, y ∈ O) → f ∈ O) : IsAlgebraic L f := by
  have : f ∈ (integralClosure (Subring.closure (L : Set K)) K).toSubring := iInf_valuationSubring_superset.le (Subring.mem_iInf.2 fun O => h O.1 O.2)
  exact (IsIntegral.map_of_comp_eq (Subring.inclusion (Subring.closure_le (t := L.toSubring).2 le_rfl)) (RingHom.id K) rfl this : IsIntegral L f).isAlgebraic
end w675311.D.w318923
