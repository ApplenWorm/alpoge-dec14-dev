module
public import P.M66245
public import P.M09180

@[expose] public section

namespace w439130.V.w618655.Field

open w439130.V.w850248 w439130.V.w850248.v791290

private theorem w020413 {K γ : Type} [Field K] [CharZero K]
    [Finite γ] (κ : IntermediateField ℚ K) (c : γ → K) (hκ : κ = gen c) :
    ∃ (m : ℕ) (j : Fin m → γ) (τ : Fin m → κ), (∀ b, (τ b : K) = c (j b)) ∧
      IsTranscendenceBasis ℚ τ := by
  classical
  let s : Set κ := Subtype.val ⁻¹' Set.range c
  have hc : Set.range c ⊆ κ := hκ ▸ IntermediateField.subset_adjoin ℚ _
  have htop : IntermediateField.adjoin ℚ s = ⊤ := by
    apply IntermediateField.lift_injective
    rw [IntermediateField.lift_adjoin, IntermediateField.lift_top]
    rw [Set.image_preimage_eq_of_subset fun x hx => ⟨⟨x, hc hx⟩, rfl⟩, hκ]
  have : Algebra.IsAlgebraic (Algebra.adjoin ℚ s) κ := by
    rw [← IntermediateField.isAlgebraic_adjoin_iff_top, htop, Algebra.isAlgebraic_iff_isIntegral]
    exact Algebra.isIntegral_of_surjective IntermediateField.topEquiv.surjective
  obtain ⟨t, w082701, ht⟩ := exists_isTranscendenceBasis_subset (R := ℚ) s
  have hfin : t.Finite := ((Set.finite_range c).preimage Subtype.val_injective.injOn).subset w082701
  let : Fintype t := hfin.fintype
  let e : Fin (Fintype.card t) ≃ t := (Fintype.equivFin t).symm
  have hj : ∀ b, ∃ g, c g = (e b : K) := fun b => w082701 (e b).2
  exact ⟨Fintype.card t, fun b => (hj b).choose, fun b => e b, fun b => (hj b).choose_spec.symm,
    ht.comp_equiv e⟩

theorem w121153 : w095271 := by
  intro dual ext X γ _ c hκ K₀ _ _ hK₀ ι n w107538 T₀ hT
  classical
  obtain ⟨t0, w846707⟩ := exists_isTranscendenceBasis (⊥ : IntermediateField ℚ K₀) K₀
  obtain ⟨d, hd⟩ := dual K₀ ⊥ t0 Subtype.val w846707
  have w080430 : LinearIndependent K₀ d := by
    refine linearIndependent_iff'.2 fun S g hg i hi => ?_
    have h := congrArg (fun w109557 : Derivation ℚ K₀ K₀ => w109557 (i : K₀)) hg
    simpa [w268920, hd.2, hi] using h
  have : Module.Finite K₀ (Derivation ℚ K₀ K₀) := Module.Finite.of_basis w107538
  have : Finite t0 := w080430.finite
  let : Fintype t0 := Fintype.ofFinite t0
  have hcard : Fintype.card t0 = n := by
    refine le_antisymm ?_ ?_
    · simpa [Module.finrank_eq_card_basis w107538] using w080430.fintype_card_le_finrank
    · have w217862 : Submodule.span K₀ (Set.range d) = ⊤ := by
        refine Submodule.eq_top_iff'.2 fun w109557 => ?_
        have hD0 : w109557 = ∑ l : t0, w109557 (l : K₀) • d l := Derivation.ext fun x => by
          rw [w268920]
          simpa using w524116 ext (RingHom.id K₀) Subtype.val w846707 d hd w109557 x
        rw [hD0]
        exact Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)
      have h := finrank_range_le_card (R := K₀) (b := d)
      rwa [Set.finrank, w217862, finrank_top, Module.finrank_eq_card_basis w107538, Fintype.card_fin] at h
  obtain ⟨m, j, τ, w242877, hτ⟩ := w020413 X.κ c hκ
  have hτ' := (w831726 _).2 hτ
  obtain ⟨w382465, w826431⟩ := dual X.κ ⊥ (Fin m) τ hτ'
  let B : Fin X.s ⊕ Fin m → X.K := Sum.elim X.T (algebraMap X.κ X.K ∘ τ)
  have w407423 : IsTranscendenceBasis ℚ B := hτ.sumElim_comp X.basis
  have hB : IsTranscendenceBasis (⊥ : IntermediateField ℚ X.K) B :=
    (w831726 _).2 w407423
  obtain ⟨D2, w750152⟩ := dual X.K ⊥ (Fin X.s ⊕ Fin m) B hB
  have hTi : ∀ i, ι (T₀ i) = X.T i := fun i => (congrFun hT i).symm
  have w905550 : ∀ i, D2 (Sum.inl i) = X.D i := fun i => Derivation.ext fun x => by
    have h := w524116 ext (RingHom.id X.K) B hB D2 w750152 (X.D i) x
    rw [Fintype.sum_sum_type] at h
    simpa [B, X.dual, X.vertical] using h.symm
  have w259202 : ∀ b g, D2 (Sum.inr b) (B g) = if Sum.inr b = g then 1 else 0 :=
    fun b => w750152.2 (Sum.inr b)
  have hpres : ∀ b, v901424 X.κ (D2 (Sum.inr b)) := fun b x hx => by
    have h := w524116 ext (algebraMap X.κ X.K) τ hτ' w382465 w826431 (D2 (Sum.inr b)) ⟨x, hx⟩
    have hb : ∀ b', D2 (Sum.inr b) (algebraMap X.κ X.K (τ b')) = if b = b' then 1 else 0 :=
      fun b' => by simpa [B] using w259202 b (Sum.inr b')
    simp only [hb, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true] at h
    have hx' : algebraMap X.κ X.K ⟨x, hx⟩ = x := rfl
    rw [hx'] at h
    rw [h]
    exact (w382465 b ⟨x, hx⟩).2
  have hti : AlgebraicIndependent ℚ (fun l : t0 => ι l) :=
    ((w831726 _).1 w846707).1.map' (f := ι.toRatAlgHom) ι.injective
  obtain ⟨B', w628619, hB'⟩ :=
    exists_isTranscendenceBasis_superset (R := ℚ) (s := Set.range fun l : t0 => ι l)
      hti.to_subtype_range
  obtain ⟨w895075, w426862⟩ := dual X.K ⊥ B' Subtype.val ((w831726 _).2 hB')
  let w901829 : t0 → Derivation ℚ X.K X.K := fun l => w895075 ⟨ι l, w628619 ⟨l, rfl⟩⟩
  have w076789 : ∀ l l' : t0, w901829 l (ι l') = if l = l' then 1 else 0 := fun l l' => by
    have h := w426862.2 ⟨ι l, w628619 ⟨l, rfl⟩⟩ ⟨ι l', w628619 ⟨l', rfl⟩⟩
    by_cases hlm : l = l'
    · subst hlm
      simpa using h
    · have w083024 : (⟨ι l, w628619 ⟨l, rfl⟩⟩ : B') ≠ ⟨ι l', w628619 ⟨l', rfl⟩⟩ := fun h' =>
        hlm (Subtype.ext (ι.injective (congrArg Subtype.val h')))
      simp only [hlm, w083024, ↓reduceIte] at h ⊢
      exact h
  let V : Derivation ℚ X.K X.K → t0 → X.K := fun E l => E (ι l)
  let W : Fin X.s ⊕ Fin m → t0 → X.K := fun g => V (D2 g)
  have w354342 : ∀ E : Derivation ℚ X.K X.K, V E = ∑ g, E (B g) • W g := fun E => funext fun l => by
    have h := w524116 ext (RingHom.id X.K) B hB D2 w750152 E (ι l)
    simpa [V, W, Finset.sum_apply] using h
  have w477261 : Submodule.span X.K (Set.range W) = ⊤ := by
    refine Submodule.eq_top_iff'.2 fun v => ?_
    have w573381 : v = ∑ l, v l • V (w901829 l) := by
      funext l
      simp [V, w076789, Finset.sum_apply]
    rw [w573381]
    refine Submodule.sum_mem _ fun l _ => Submodule.smul_mem _ _ ?_
    rw [w354342]
    exact Submodule.sum_mem _ fun g _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨g, rfl⟩)
  have hWl : LinearIndependent X.K (W ∘ Sum.inl) := by
    refine linearIndependent_iff'.2 fun S a ha i hi => ?_
    have h1 : ∀ l : t0, ∑ i' ∈ S, a i' * X.D i' (ι l) = 0 := fun l => by
      have := congrFun ha l
      simpa [W, V, w905550, Finset.sum_apply] using this
    have h2 : ∑ i' ∈ S, a i' * X.D i' (ι (T₀ i)) = 0 := by
      have hc : ∀ i', X.D i' (ι (T₀ i)) = ∑ l : t0, X.D i' (ι l) * ι (d l (T₀ i)) := fun i' =>
        w524116 ext ι Subtype.val w846707 d hd (X.D i') (T₀ i)
      simp_rw [hc, Finset.mul_sum, ← mul_assoc]
      rw [Finset.sum_comm]
      simp [← Finset.sum_mul, h1]
    simpa [hTi, X.dual, hi] using h2
  obtain ⟨k, σ, w099518, hli⟩ := w610510 W hWl w477261
  rw [Module.finrank_fintype_fun_eq_card, hcard] at w099518
  let δ : Fin k → Derivation ℚ X.K X.K := fun a => D2 (Sum.inr (σ a))
  let e : Fin k ⊕ Fin X.s ≃ Fin n := finSumFinEquiv.trans (finCongr w099518)
  let M : Fin k ⊕ Fin X.s → Fin n → X.K := fun r i =>
    ∑ l : t0, Sum.elim δ X.D r (ι l) * ι (w107538.repr (d l) i)
  have hdx : ∀ l x, d l x = ∑ i, w107538.repr (d l) i * w107538 i x := fun l x => by
    conv_lhs => rw [← w107538.sum_repr (d l)]
    exact w268920 _ _ _ x
  have hM : ∀ r x, Sum.elim δ X.D r (ι x) = ∑ i, M r i * ι (w107538 i x) := fun r x => by
    rw [w524116 ext ι Subtype.val w846707 d hd (Sum.elim δ X.D r) x]
    simp only [M, hdx, map_sum, map_mul, Finset.mul_sum, Finset.sum_mul, mul_assoc]
    exact Finset.sum_comm
  have hV : LinearIndependent X.K fun r (l : t0) => Sum.elim δ X.D r (ι l) := by
    convert hli using 1
    funext r
    rcases r with a | i
    · rfl
    · simp [W, V, w905550]
  have hcj : ∀ b, B (Sum.inr b) = c (j b) := w242877
  refine ⟨k, m, e, δ, _, j, w020091 ι e w107538 _ M hM Subtype.val hV, ?_,
    fun a => ⟨hpres _, fun i => ?_, fun b => ?_⟩, fun u => w019389 ι e w107538 _ M hM u⟩
  · convert w407423.comp_equiv (Equiv.sumComm (Fin m) (Fin X.s)) using 1
    funext g
    rcases g with b | i
    · exact (hcj b).symm
    · rfl
  · simpa [B] using w259202 (σ a) (Sum.inl i)
  · rw [← hcj]
    by_cases hb : σ a = b <;> simp [δ, w259202, hb]

end w439130.V.w618655.Field
