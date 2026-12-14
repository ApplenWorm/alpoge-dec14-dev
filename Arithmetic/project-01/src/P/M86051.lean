import Mathlib
set_option autoImplicit false
noncomputable section
namespace w803620.w725252
open IntermediateField Set
variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem w580646 {N : ℕ} (ξ : Fin N → K) (h : adjoin k (range ξ) = ⊤) (W : IntermediateField k K) :
    ∃ (l : ℕ) (s : Fin l → K), range s ⊆ range ξ ∧ IsTranscendenceBasis W s := by
  have t : adjoin W (range ξ) = ⊤ := eq_top_iff.2 fun a _ =>
    (adjoin_le_iff.2 (subset_adjoin W (range ξ)) : adjoin k (range ξ) ≤ (adjoin W (range ξ)).restrictScalars k) (h ▸ mem_top)
  have a : Algebra.IsAlgebraic (adjoin W (range ξ)) K := ⟨fun x => isAlgebraic_algebraMap (⟨x, t ▸ mem_top⟩ : adjoin W (range ξ))⟩
  have := isAlgebraic_adjoin_iff_top.1 a
  obtain ⟨T, sub, hT⟩ := exists_isTranscendenceBasis_subset (R := W) (range ξ)
  have := ((finite_range ξ).subset sub).to_subtype
  obtain ⟨l, ⟨e⟩⟩ := Finite.exists_equiv_fin T
  exact ⟨l, Subtype.val ∘ e.symm, range_subset_iff.2 fun i => sub (e.symm i).2, hT.comp_equiv e.symm⟩

theorem w281695 [IsAlgClosed k] (a : K) (h : IsAlgebraic k a) : a ∈ (⊥ : IntermediateField k K) :=
  mem_bot.2 (minpoly.mem_range_of_degree_eq_one _ a (IsAlgClosed.degree_eq_one_of_irreducible _ (minpoly.irreducible h.isIntegral)))

theorem v308409 (O : ValuationSubring K) (s : K) {H : O.ValueGroup} (h1 : 1 ≤ H) (h2 : O.valuation s ≤ H) :
    ∃ u ∈ O, ∃ c : K, 1 ≤ H ^ 2 * O.valuation c ∧ ∀ δ : Derivation k K K, δ u = c * δ s := by
  by_cases h : s ∈ O
  · exact ⟨s, h, 1, by rw [map_one, mul_one]; exact one_le_pow₀ h1, fun δ => (one_mul _).symm⟩
  have s0 : O.valuation s ≠ 0 := (map_ne_zero _).2 fun e => h (e ▸ O.zero_mem)
  refine ⟨s⁻¹, (O.mem_or_inv_mem s).resolve_left h, -s⁻¹ ^ 2, ?_, fun δ => by rw [δ.leibniz_inv, smul_eq_mul]⟩
  rw [Valuation.map_neg, map_pow, map_inv₀, ← mul_pow]
  exact one_le_pow₀ ((mul_inv_cancel₀ s0).ge.trans (mul_le_mul' h2 le_rfl))

theorem w683382 {W : Type} [Field W] (φ : W →+* K) {d l : ℕ} (M : Matrix (Fin d ⊕ Fin l) (Fin d ⊕ Fin l) K) (A : Matrix (Fin d) (Fin d) W) (c : Fin l → K)
    (h1 : ∀ i j, M (.inl i) (.inl j) = φ (A i j)) (h2 : ∀ i j, M (.inr i) (.inl j) = 0) (h3 : ∀ i j, M (.inr i) (.inr j) = c j * if i = j then 1 else 0) :
    M.det = φ A.det * ∏ j, c j := by
  have : M = Matrix.fromBlocks (φ.mapMatrix A) M.toBlocks₁₂ 0 (Matrix.diagonal c) := by
    ext (i | i) (j | j)
    · exact h1 i j
    · rfl
    · exact h2 i j
    · rw [h3, Matrix.fromBlocks_apply₂₂, Matrix.diagonal_apply]
      split_ifs with e <;> simp [e]
  rw [this, Matrix.det_fromBlocks_zero₂₁, Matrix.det_diagonal, RingHom.map_det]

theorem w596958 (O : ValuationSubring K) {l n m : ℕ} (c : Fin l → K) {H : O.ValueGroup} (h1 : 1 ≤ H) (hc : ∀ j, 1 ≤ H ^ 2 * O.valuation (c j)) (ln : l ≤ n) {a : K} (ha : a ∈ O)
    (x J : K) : O.valuation (a * x ^ m * J ^ m) ≤ H ^ (2 * n * m) * O.valuation (J * (x * ∏ j, c j)) ^ m := by
  have p : 1 ≤ H ^ (2 * n) * O.valuation (∏ j, c j) := by
    have := Finset.one_le_prod (s := Finset.univ) fun j _ => hc j
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← map_prod] at this
    rw [pow_mul]
    exact this.trans (mul_le_mul' (pow_le_pow_right₀ (one_le_pow₀ h1) ln) le_rfl)
  rw [mul_assoc a, ← mul_pow, map_mul, map_pow, pow_mul, ← mul_pow]
  refine (mul_le_of_le_one_left' ((O.valuation_le_one_iff a).2 ha)).trans (pow_le_pow_left' ?_ m)
  rw [← mul_assoc J, mul_comm J, map_mul _ (x * J), mul_left_comm]
  exact le_mul_of_one_le_right' p

theorem v343061 (W : IntermediateField k K) (R : W → Prop) (h : adjoin k {a | ∃ g g', R g ∧ R g' ∧ a = g / g'} = ⊤) {J : K} (w847787 : J ≠ 0) :
    W = adjoin k {a | ∃ g ∈ Submodule.span k {x | ∃ w, R w ∧ x = (w : K) * J}, ∃ g' ∈ Submodule.span k {x | ∃ w, R w ∧ x = (w : K) * J}, a = g / g'} := by
  generalize hE : Submodule.span k {x | ∃ w, R w ∧ x = (w : K) * J} = E
  have e1 : ∀ g ∈ E, g / J ∈ W := fun g hg => by
    subst hE
    induction hg using Submodule.span_induction with
    | mem x hx => obtain ⟨w, -, rfl⟩ := hx; rw [mul_div_cancel_right₀ _ w847787]; exact w.2
    | zero => rw [zero_div]; exact zero_mem W
    | add x y _ _ a b => rw [add_div]; exact add_mem a b
    | smul c x _ a => rw [smul_div_assoc]; exact W.smul_mem a
  have e2 : ∀ w, R w → (w : K) * J ∈ E := fun w r => hE ▸ Submodule.subset_span ⟨w, r, rfl⟩
  refine le_antisymm (fun a ha => ?_) (adjoin_le_iff.2 ?_)
  · refine (adjoin_le_iff.2 ?_ : adjoin k {a | ∃ g g', R g ∧ R g' ∧ a = g / g'} ≤ (adjoin k {a | ∃ g ∈ E, ∃ g' ∈ E, a = g / g'}).comap W.val) (h ▸ mem_top : (⟨a, ha⟩ : W) ∈ _)
    rintro _ ⟨g, g', r, r', rfl⟩
    exact subset_adjoin k {a | ∃ g ∈ E, ∃ g' ∈ E, a = g / g'} ⟨_, e2 g r, _, e2 g' r', by rw [mul_div_mul_right _ _ w847787, map_div₀]; rfl⟩
  · rintro _ ⟨g, hg, g', hg', rfl⟩
    rw [← div_div_div_cancel_right₀ w847787]
    exact div_mem (e1 g hg) (e1 g' hg')

theorem w083519 (h : (⊤ : IntermediateField k K).FG) : ∃ (N : ℕ) (ξ : Fin N → K), adjoin k (range ξ) = ⊤ := by
  obtain ⟨S, hS⟩ := h
  obtain ⟨N, ξ, -, e⟩ := S.finite_toSet.fin_param
  exact ⟨N, ξ, e ▸ hS⟩

theorem w763032 (h : (⊤ : IntermediateField k K).FG) : ∃ (n : ℕ) (y : Fin n → K), IsTranscendenceBasis k y := by
  obtain ⟨N, ξ, t⟩ := w083519 h
  have a : Algebra.IsAlgebraic (adjoin k (range ξ)) K := ⟨fun x => isAlgebraic_algebraMap (⟨x, t ▸ mem_top⟩ : adjoin k (range ξ))⟩
  have := isAlgebraic_adjoin_iff_top.1 a
  obtain ⟨T, sub, hT⟩ := exists_isTranscendenceBasis_subset (R := k) (range ξ)
  have := ((finite_range ξ).subset sub).to_subtype
  obtain ⟨l, ⟨e⟩⟩ := Finite.exists_equiv_fin T
  exact ⟨l, _, hT.comp_equiv e.symm⟩

theorem w074208 {n d l : ℕ} {y : Fin n → K} {Z : Fin d ⊕ Fin l → K} (a : IsTranscendenceBasis k y) (b : IsTranscendenceBasis k Z) : d + l = n := by
  have := b.cardinalMk_eq_trdeg.trans a.cardinalMk_eq_trdeg.symm
  rw [Cardinal.mk_fintype, Cardinal.mk_fintype, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin] at this
  exact_mod_cast this
end w803620.w725252
