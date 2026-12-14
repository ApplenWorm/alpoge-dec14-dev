import P.M92422

noncomputable section

open Module Filter IntermediateField
open scoped LaurentSeries IntermediateField.algebraAdjoinAdjoin

namespace w439130.w705092.Field

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem w861533 [PerfectField k] {t : K} (ht : Transcendental k t) [FiniteDimensional k⟮t⟯ K] :
    ∃ b : Fin (finrank k⟮t⟯ K) → K, LinearIndependent (Algebra.adjoin k {t}) b ∧
      ∀ f, IsIntegral (Algebra.adjoin k {t}) f ↔ f ∈ Submodule.span (Algebra.adjoin k {t}) (Set.range b) := by
  have := w557687 ht
  have := w364130 ht
  have := integralClosure.isFractionRing_of_finite_extension (A := Algebra.adjoin k {t}) k⟮t⟯ K
  let R := integralClosure (Algebra.adjoin k {t}) K
  let b := Module.finBasisOfFinrankEq (Algebra.adjoin k {t}) R
    (IsFractionRing.finrank_eq (Algebra.adjoin k {t}) k⟮t⟯ R K).symm
  refine ⟨R.val.toLinearMap ∘ b, b.linearIndependent.map' _ (LinearMap.ker_eq_bot.2 Subtype.val_injective), fun f => ?_⟩
  rw [Set.range_comp, ← Submodule.map_span, b.span_eq]
  exact ⟨fun h => ⟨⟨f, h⟩, trivial, rfl⟩, fun ⟨x, _, h⟩ => h ▸ x.2⟩

theorem w692841 [PerfectField k] {t : K} (ht : Transcendental k t) [FiniteDimensional k⟮t⟯ K] (m : ℕ) :
    ∃ W : Submodule k K, FiniteDimensional k W ∧ finrank k W ≤ m * finrank k⟮t⟯ K ∧
      ∀ f, IsIntegral (Algebra.adjoin k {t}) (f * t ^ m) → ∃ w ∈ W, IsIntegral (Algebra.adjoin k {t}) (f - w) := by
  obtain ⟨b, -, hb⟩ := w861533 ht
  have h0 : t ≠ 0 := fun h => ht (h ▸ isAlgebraic_zero)
  have step : ∀ r ∈ Submodule.span (Algebra.adjoin k {t}) (Set.range b), ∃ v ∈ Submodule.span k (Set.range b),
      ∃ s ∈ Submodule.span (Algebra.adjoin k {t}) (Set.range b), r = v + t * s := by
    intro r hr
    induction hr using Submodule.span_induction with
    | mem x hx => exact ⟨x, Submodule.subset_span hx, 0, zero_mem _, by simp⟩
    | zero => exact ⟨0, zero_mem _, 0, zero_mem _, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨v, w573381, s, hs, rfl⟩ := hx
      obtain ⟨v', hv', s', hs', rfl⟩ := hy
      exact ⟨_, add_mem w573381 hv', _, add_mem hs hs', by ring⟩
    | smul a x hx ih =>
      obtain ⟨v, w573381, s, hs, e⟩ := ih
      obtain ⟨p, hp⟩ : ∃ p : Polynomial k, Polynomial.aeval t p = a.1 := by
        simpa [Algebra.adjoin_singleton_eq_range_aeval] using a.2
      refine ⟨_, Submodule.smul_mem _ (p.coeff 0) w573381, _, add_mem (Submodule.smul_of_tower_mem _ (p.coeff 0) hs)
        (Submodule.smul_mem _ ⟨_, Polynomial.aeval_mem_adjoin_singleton k t (p := p.divX)⟩ hx), ?_⟩
      rw [← p.X_mul_divX_add, map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C] at hp
      simp only [Subalgebra.smul_def, smul_eq_mul, ← hp, Algebra.smul_def (p.coeff 0)]
      linear_combination algebraMap k K (p.coeff 0) * e
  induction m with
  | zero => exact ⟨⊥, inferInstance, by simp, fun f hf => ⟨0, zero_mem _, by simpa using hf⟩⟩
  | succ m ih =>
    obtain ⟨W, _, hW, h⟩ := ih
    let U := (Submodule.span k (Set.range b)).map (LinearMap.mulRight k (t ^ (m + 1))⁻¹)
    have := FiniteDimensional.span_of_finite k (Set.finite_range b)
    have hU : finrank k U ≤ finrank k⟮t⟯ K :=
      (Submodule.finrank_map_le _ _).trans (by simpa [Set.finrank] using finrank_range_le_card (R := k) b)
    refine ⟨W ⊔ U, inferInstance, (Submodule.finrank_add_le_finrank_add_finrank W U).trans (by rw [add_mul]; omega),
      fun f hf => ?_⟩
    obtain ⟨v, w573381, s, hs, e⟩ := step _ ((hb _).1 hf)
    obtain ⟨w, hw, hi⟩ := h (f - v * (t ^ (m + 1))⁻¹) (by
      convert (hb _).2 hs using 1
      field_simp
      linear_combination t ^ m * e)
    exact ⟨_, Submodule.add_mem_sup hw ⟨v, w573381, rfl⟩, by convert hi using 1; simp only [LinearMap.mulRight_apply]; ring⟩

end w439130.w705092.Field
