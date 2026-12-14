import Mathlib
set_option autoImplicit false
namespace w258468.w949994.C
open Set IntermediateField
variable {k K σ : Type} [Field k] [Field K] [Algebra k K] {z : σ → K}

theorem v343061 (h : IsTranscendenceBasis k z) {U : Submodule k K} (n : U ≠ ⊥) (a : Algebra.IsAlgebraic (adjoin k {a | ∃ g ∈ U, ∃ g' ∈ U, a = g / g'}) K) :
    ∃ (y : σ → K) (g : K), IsTranscendenceBasis k y ∧ g ≠ 0 ∧ ∀ a ∈ insert 1 (range y), g * a ∈ U := by
  obtain ⟨g, m, w586492⟩ := U.ne_bot_iff.1 n
  have e : adjoin k {a | ∃ g ∈ U, ∃ g' ∈ U, a = g / g'} = adjoin k {a | g * a ∈ U} := le_antisymm (adjoin_le_iff.2 (by
    rintro _ ⟨a, p, b, q, rfl⟩
    rw [← div_div_div_cancel_right₀ w586492]
    exact div_mem (subset_adjoin k _ (show g * (a / g) ∈ U by rwa [mul_div_cancel₀ _ w586492])) (subset_adjoin k _ (show g * (b / g) ∈ U by rwa [mul_div_cancel₀ _ w586492]))))
    (adjoin.mono _ _ _ fun a p => ⟨_, p, g, m, (mul_div_cancel_left₀ a w586492).symm⟩)
  rw [e, isAlgebraic_adjoin_iff_top] at a
  obtain ⟨Y, s, hY⟩ := exists_isTranscendenceBasis_subset (R := k) {a | g * a ∈ U}
  obtain ⟨ε⟩ := Cardinal.eq.1 (h.cardinalMk_eq hY)
  refine ⟨_, g, hY.comp_equiv ε, w586492, ?_⟩
  rintro _ (rfl | ⟨i, rfl⟩)
  exacts [by rwa [mul_one], s (ε i).2]

theorem ext (h : IsTranscendenceBasis k z) {F τ : Type} [Field F] [Algebra k F] [Algebra F K] [IsScalarTower k F K] {y : τ → K} (b : IsTranscendenceBasis F y) :
    ∃ (z' : σ → K) (e : τ ↪ σ), IsTranscendenceBasis k z' ∧ z' ∘ e = y ∧ ∀ i ∉ range e, z' i ∈ range (algebraMap F K) := by
  obtain ⟨t, ht⟩ := exists_isTranscendenceBasis k F
  have s := ht.sumElim_comp b
  obtain ⟨ε⟩ := Cardinal.eq.1 (h.cardinalMk_eq s)
  refine ⟨_, Function.Embedding.inl.trans ε.symm.toEmbedding, s.comp_equiv ε, funext fun i => by simp, fun i n => ?_⟩
  obtain ⟨j | j, rfl⟩ := ε.symm.surjective i
  exacts [absurd ⟨j, rfl⟩ n, ⟨j, by simp⟩]

theorem v704198 {U V : Submodule k K} (h : V.FG) {c : K} (c0 : c ≠ 0) (m : ∀ g ∈ U, c * g ∈ V) : U.FG :=
  have := Module.Finite.iff_fg.2 (h.map (LinearMap.mulLeft k c⁻¹))
  Module.Finite.iff_fg.1 (Submodule.finiteDimensional_of_le (S₂ := V.map (LinearMap.mulLeft k c⁻¹)) fun g p => ⟨_, m g p, inv_mul_cancel_left₀ c0 g⟩)

theorem ex (m : ℕ) {r : ℕ} (h : 0 < r) : m - m ⌈/⌉ r ≤ m - m ⌈/⌉ m := by
  rcases m.eq_zero_or_pos with rfl | p
  · simp
  have a : m ⌈/⌉ m ≤ 1 := (ceilDiv_le_iff_le_mul p).2 (mul_one m).ge
  have b : ¬ m ⌈/⌉ r ≤ 0 := fun q => p.not_ge ((ceilDiv_le_iff_le_mul h).1 q)
  omega

theorem v081207 (O : ValuationSubring K) {J : K} (w847787 : J ≠ 0) (g w : K) (γ : O.ValueGroup) (m : ℕ) :
    O.valuation (g * J⁻¹ ^ m) ≤ γ * O.valuation w ^ m ↔ O.valuation g ≤ γ * O.valuation (J * w) ^ m := by
  rw [map_mul, map_pow, map_inv₀, inv_pow, mul_inv_le_iff₀ (pow_pos ((Valuation.pos_iff _).2 w847787) m), map_mul, mul_pow, mul_assoc, mul_comm (_ ^ m)]

end w258468.w949994.C
