import P.M32657
set_option autoImplicit false

namespace w803620.w723555.w050903
open IntermediateField Submodule Set Module
open scoped IntermediateField.algebraAdjoinAdjoin
variable {k K ι : Type} [Field k] [Field K] [Algebra k K]
theorem w375114 {A : Type} [CommRing A] [Algebra A K] (O : ValuationSubring K) (h : ∀ a, algebraMap A K a ∈ O) {s : ι → K} {γ : O.ValueGroup} (hs : ∀ i, O.valuation (s i) ≤ γ)
    {x : K} (hx : x ∈ span A (range s)) : O.valuation x ≤ γ := by
  obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hx
  refine O.valuation.map_sum_le fun i _ => ?_
  beta_reduce
  rw [Algebra.smul_def, map_mul]
  exact (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 (h _))).trans (hs i)
theorem v537254 [Finite ι] (s : ι → K) (t : K) (m : ℕ) (ht : Transcendental k t) : ∃ W ≤ span k (range s),
    (∀ f ∈ W, ∃ g ∈ span (Algebra.adjoin k {t}) (range s), f = t ^ m * g) ∧ finrank k (span k (range s)) ≤ finrank k W + m * finrank k⟮t⟯ (span k⟮t⟯ (range s)) := by
  let e := Polynomial.algEquivOfTranscendental k t ht
  have : IsPrincipalIdealRing (Algebra.adjoin k {t}) := .of_surjective e e.surjective
  have := Module.Finite.span_of_finite (Algebra.adjoin k {t}) (finite_range s)
  have := Module.Finite.span_of_finite k⟮t⟯ (finite_range s)
  have := Module.Finite.span_of_finite k (finite_range s)
  obtain ⟨ρ, ⟨b⟩⟩ : ∃ ρ, Nonempty (Basis (Fin ρ) (Algebra.adjoin k {t}) (span (Algebra.adjoin k {t}) (range s))) := ⟨_, ⟨Module.finBasis _ _⟩⟩
  have li : LinearIndependent k⟮t⟯ fun i => (⟨b i, span_subset_span _ k⟮t⟯ _ (b i).2⟩ : span k⟮t⟯ (range s)) := .of_comp (Submodule.subtype _)
    ((LinearIndependent.iff_fractionRing (Algebra.adjoin k {t}) k⟮t⟯).1 (b.linearIndependent.map' (Submodule.subtype _) (ker_subtype _)))
  let j : span k (range s) →ₗ[k] span (Algebra.adjoin k {t}) (range s) := ⟨⟨fun f => ⟨f, span_subset_span k _ _ f.2⟩, fun _ _ => rfl⟩, fun _ _ => rfl⟩
  let Φ : span k (range s) →ₗ[k] Fin m × Fin ρ → k := .pi fun p => Polynomial.lcoeff k p.1 ∘ₗ e.symm.toLinearMap ∘ₗ (b.coord p.2).restrictScalars k ∘ₗ j
  refine ⟨(LinearMap.ker Φ).map (Submodule.subtype _), map_subtype_le _ _, ?_, ?_⟩
  · rintro _ ⟨f, hf, rfl⟩
    choose c hc using fun i => (Polynomial.X_pow_dvd_iff (f := e.symm (b.repr (j f) i)) (n := m)).2 fun d hd => congrFun (LinearMap.mem_ker.1 hf) (⟨d, hd⟩, i)
    have q : j f = e Polynomial.X ^ m • ∑ i, e (c i) • b i := by
      rw [← b.sum_repr (j f), Finset.smul_sum]
      exact Finset.sum_congr rfl fun i _ => by rw [smul_smul, ← map_pow, ← map_mul, ← hc, e.apply_symm_apply]
    refine ⟨_, (∑ i, e (c i) • b i).2, (congrArg Subtype.val q).trans ?_⟩
    rw [Submodule.coe_smul, Algebra.smul_def, map_pow, show algebraMap _ K (e Polynomial.X) = t by simp [e]]
  · rw [finrank_map_subtype_eq, ← Φ.finrank_range_add_finrank_ker, add_comm]
    refine Nat.add_le_add_left ((finrank_le _).trans ?_) _
    rw [finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_fin]
    exact Nat.mul_le_mul_left _ li.fintype_card_le_finrank
end w803620.w723555.w050903
open w803620.w723555.w050903 IntermediateField in
theorem w803620.w723555.w236196 : w803620.w838171 := by
  intro k K _ _ _ _ ι _ s u m hu
  obtain ⟨W, le, h, d⟩ := v537254 s u⁻¹ m fun q => hu (IsAlgebraic.inv_iff.1 q)
  have e : k⟮u⁻¹⟯ = k⟮u⟯ := le_antisymm (adjoin_simple_le_iff.2 (inv_mem (mem_adjoin_simple_self k u)))
    (adjoin_simple_le_iff.2 (inv_mem_iff.1 (mem_adjoin_simple_self k u⁻¹)))
  rw [e] at d
  refine ⟨W, le, fun f hf O w628036 => ?_, d⟩
  have hs : ∀ i, O.valuation (s i) ≤ w955610.w874281 O s := fun i => Finset.le_sup (f := fun i => O.valuation (s i)) (Finset.mem_univ i)
  rcases O.mem_or_inv_mem u with q | q
  · rw [map_mul]
    exact (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 (pow_mem q m))).trans (w375114 O w628036 hs (le hf))
  · obtain ⟨g, hg, rfl⟩ := h f hf
    rw [inv_pow, mul_inv_cancel_left₀ (pow_ne_zero m fun z : u = 0 => hu (z ▸ isAlgebraic_zero))]
    exact w375114 O (fun a => Algebra.adjoin_le (S := ⟨O.toSubring.toSubsemiring, w628036⟩) (Set.singleton_subset_iff.2 q) a.2) hs hg
