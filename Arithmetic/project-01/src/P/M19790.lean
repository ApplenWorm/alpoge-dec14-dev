import P.M80833
set_option autoImplicit false

open w803620 Set IntermediateField
namespace w675311.K

namespace w012389
variable {k K σ : Type} [Field k] [Field K] [Algebra k K]

theorem v798554 (F : IntermediateField k K) {x : K} (h : Transcendental F x) : ∃ O : ValuationSubring K, (F : Set K) ⊆ O ∧ x ∉ O := by
  by_contra! c
  have m : x ∈ (integralClosure (Subring.closure (F.toSubfield.toSubring : Set K)) K).toSubring := by
    rw [← iInf_valuationSubring_superset, Subring.mem_iInf]
    exact fun V => c V.1 V.2
  rw [Subring.closure_eq] at m
  exact h (IsIntegral.isAlgebraic (R := F) m)

theorem w553883 [Fintype σ] [DecidableEq σ] {u : σ → K} (h : IsTranscendenceBasis k u) (i : σ) : ∃ O, w220459 k O u i := by
  have t : Transcendental (adjoin k (u '' {i}ᶜ)) (u i) := IntermediateField.transcendental_adjoin_iff.2 (h.1.transcendental_adjoin fun m => m rfl)
  obtain ⟨O, s, n⟩ := v798554 _ (x := (u i)⁻¹) fun a => t (IsAlgebraic.inv_iff.1 a)
  refine ⟨O, h, not_le.1 fun l => n ((O.valuation_le_one_iff _).1 (by rw [map_inv₀]; exact inv_le_one_of_one_le₀ l)), fun P p v => ?_⟩
  have m : MvPolynomial.aeval u P ∈ adjoin k (u '' {i}ᶜ) := by
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
    exact sum_mem fun d w457948 => mul_mem (IntermediateField.algebraMap_mem _ _) (prod_mem fun j w353001 => pow_mem (subset_adjoin k (u '' {i}ᶜ)
      (mem_image_of_mem u fun e => v ((MvPolynomial.mem_vars i).2 ⟨d, w457948, mem_singleton_iff.1 e ▸ w353001⟩))) _)
  have z : MvPolynomial.aeval u P ≠ 0 := fun e => p (h.1.eq_zero_of_aeval_eq_zero P e)
  have l := (O.valuation_le_one_iff _).2 (s (inv_mem m))
  rw [map_inv₀, inv_le_one₀ (O.valuation.pos_iff.2 z)] at l
  exact le_antisymm ((O.valuation_le_one_iff _).2 (s m)) l

theorem fin (fg : v021549 k K) {u : σ → K} (h : IsTranscendenceBasis k u) : Finite σ := by
  obtain ⟨S, e⟩ := fg
  have : Algebra.IsAlgebraic (Algebra.adjoin k (S : Set K)) K := IntermediateField.isAlgebraic_adjoin_iff_top.1
    ⟨fun z => isAlgebraic_algebraMap (⟨z, e.ge mem_top⟩ : adjoin k (S : Set K))⟩
  exact Cardinal.lt_aleph0_iff_finite.1 ((h.cardinalMk_eq_trdeg.trans_le (Algebra.IsAlgebraic.trdeg_le_cardinalMk k (S : Set K))).trans_lt
    S.finite_toSet.lt_aleph0)

end w012389

open w012389 in
theorem w538490 : w914356 → w647378 → w071642 := by
  intro o fl k K _ _ _ _ p m τ π fg ind fr I
  classical
  by_contra c
  have w674330 : AlgebraicIndependent k fun a : Option (Fin p) => a.elim (π I)⁻¹ τ := AlgebraicIndependent.option_iff.2
    ⟨ind, IntermediateField.transcendental_adjoin_iff.1 fun a => c (IsAlgebraic.inv_iff.1 a)⟩
  obtain ⟨t, s, tb⟩ := exists_isTranscendenceBasis_superset (R := k) w674330.to_subtype_range
  have := fin fg tb
  have := Fintype.ofFinite t
  obtain ⟨e, he⟩ : ∃ e : Option (Fin p) → t, ∀ a, (e a : K) = a.elim (π I)⁻¹ τ := ⟨fun a => ⟨_, s ⟨a, rfl⟩⟩, fun _ => rfl⟩
  have inj : ∀ a b, e a = e b ↔ a = b := fun a b => ⟨fun h => w674330.injective ((he a).symm.trans ((congrArg Subtype.val h).trans (he b))), congrArg e⟩
  obtain ⟨O, d⟩ := w553883 tb (e none)
  obtain ⟨D, w357546, -⟩ := (o.w676138 k K fg _ _ tb).1
  obtain ⟨⟨-, w628036⟩, -, ⟨ϖ, hϖ⟩, -⟩ := o.w102785 k K fg _ O _ _ d
  have l := w732818.v537254 (fr O w628036) (fun s => D (e (some (I s)))) (fun _ => 1) (fun s z _ => by
    simpa [inj] using (fl k K fg _ O _ _ D ϖ d w357546 hϖ (e (some (I s))) z).1) 0
  have du : ∀ a b, D (e (some a)) (τ b) = if a = b then 1 else 0 := fun a b => by simpa [inj, he] using w357546.dual (e (some a)) (e (some b))
  have v : w668941 π (fun s a => D (e (some (I s))) (τ a)) = π I := by
    simp only [du, w668941]
    rw [Finset.sum_eq_single I (fun J _ n => ?_) fun n => absurd (Finset.mem_univ I) n]
    · simp
    · obtain ⟨s, n⟩ := Function.ne_iff.1 n
      rw [Finset.prod_eq_zero (Finset.mem_univ s) (if_neg n.symm), mul_zero]
  rw [v, Finset.prod_const_one, mul_one, show w341306.v122109 τ 0 = 1 from rfl, one_mul, ← O.valuation_le_one_iff] at l
  have z := w674330.ne_zero none
  have w := d.2.1
  rw [he, Option.elim_none, map_inv₀, inv_lt_one₀ (O.valuation.pos_iff.2 fun h => z (by simp [h]))] at w
  exact w.not_ge l

end w675311.K
