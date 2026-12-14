import Mathlib

set_option autoImplicit false
noncomputable section
namespace w803620.w465195
open IntermediateField Set

lemma v957874 {L ι : Type} [Field L] (s : Finset ι) (a b t : ι → L) (r : L) :
    ∑ i ∈ s, (a i - r * b i) * t i = ∑ i ∈ s, a i * t i - r * ∑ i ∈ s, b i * t i := by
  simp only [sub_mul, mul_assoc, Finset.sum_sub_distrib, Finset.mul_sum]

lemma w704094 {L ι : Type} [Field L] (S : Set (L →+* L)) (W : Subfield L) (hW : ∀ σ ∈ S, ∀ a ∈ W, σ a ∈ W) (v v' : ι → L)
    (w573381 : ∀ σ ∈ S, ∀ i, σ (v i) = v i) (s : Finset ι) : ∀ w : ι → L, (∀ i ∈ s, w i ∈ W) → ∑ i ∈ s, w i * v i = 0 →
      ∑ i ∈ s, w i * v' i ≠ 0 → ∃ c : ι → L, (∀ i ∈ s, c i ∈ W ∧ ∀ σ ∈ S, σ (c i) = c i) ∧ ∑ i ∈ s, c i * v i = 0 ∧
        ∑ i ∈ s, c i * v' i ≠ 0 := by
  classical
  induction s using Finset.eraseInduction with
  | H s ih =>
  have key : ∀ i₀ ∈ s, ∀ u : ι → L, (∀ i ∈ s, u i ∈ W) → u i₀ = 0 → ∑ i ∈ s, u i * v i = 0 → ∑ i ∈ s, u i * v' i ≠ 0 →
      ∃ c : ι → L, (∀ i ∈ s, c i ∈ W ∧ ∀ σ ∈ S, σ (c i) = c i) ∧ ∑ i ∈ s, c i * v i = 0 ∧ ∑ i ∈ s, c i * v' i ≠ 0 := by
    intro i₀ h0 u hu hz h1 h2
    have e1 : ∀ u t : ι → L, u i₀ = 0 → ∑ i ∈ s.erase i₀, u i * t i = ∑ i ∈ s, u i * t i := fun u t h =>
      Finset.sum_erase s (by rw [h, zero_mul])
    obtain ⟨c, hc, h3, h4⟩ := ih i₀ h0 u (fun i hi => hu i (Finset.mem_of_mem_erase hi)) (by rwa [e1 u v hz])
      (by rwa [e1 u v' hz])
    have e2 : ∀ t : ι → L, ∑ i ∈ s, Function.update c i₀ 0 i * t i = ∑ i ∈ s.erase i₀, c i * t i := fun t => by
      rw [← e1 _ t (Function.update_self ..)]
      exact Finset.sum_congr rfl fun i hi => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
    refine ⟨Function.update c i₀ 0, fun i hi => ?_, by rwa [e2], by rwa [e2]⟩
    by_cases h : i = i₀
    · rw [h, Function.update_self]
      exact ⟨W.zero_mem, fun σ _ => map_zero σ⟩
    · rw [Function.update_of_ne h]
      exact hc i (Finset.mem_erase.2 ⟨h, hi⟩)
  intro w hw h1 h2
  obtain ⟨i₀, h0, w713276⟩ := Finset.exists_ne_zero_of_sum_ne_zero h2
  have hw0 := left_ne_zero_of_mul w713276
  obtain ⟨u, hu, hu0, h3, h4⟩ : ∃ u : ι → L, (∀ i ∈ s, u i ∈ W) ∧ u i₀ = 1 ∧ ∑ i ∈ s, u i * v i = 0 ∧
      ∑ i ∈ s, u i * v' i ≠ 0 := by
    refine ⟨fun i => (w i₀)⁻¹ * w i, fun i hi => W.mul_mem (W.inv_mem (hw _ h0)) (hw i hi), inv_mul_cancel₀ hw0, ?_, ?_⟩
    · simp only [mul_assoc, ← Finset.mul_sum, h1, mul_zero]
    · simp only [mul_assoc, ← Finset.mul_sum]
      exact mul_ne_zero (inv_ne_zero hw0) h2
  by_cases hf : ∀ i ∈ s, ∀ σ ∈ S, σ (u i) = u i
  · exact ⟨u, fun i hi => ⟨hu i hi, hf i hi⟩, h3, h4⟩
  simp only [not_forall] at hf
  obtain ⟨i₁, hi₁, σ, hσ, hf⟩ := hf
  have hd : ∀ i ∈ s, u i - σ (u i) ∈ W := fun i hi => W.sub_mem (hu i hi) (hW σ hσ _ (hu i hi))
  have h5 : ∑ i ∈ s, (u i - σ (u i)) * v i = 0 := by
    have w911673 := congrArg σ h3
    simp only [map_sum, map_mul, w573381 σ hσ, map_zero] at w911673
    simp only [sub_mul, Finset.sum_sub_distrib, h3, w911673, sub_zero]
  by_cases w911673 : ∑ i ∈ s, (u i - σ (u i)) * v' i = 0
  · refine key i₁ hi₁ (fun i => u i - u i₁ / (u i₁ - σ (u i₁)) * (u i - σ (u i)))
      (fun i hi => W.sub_mem (hu i hi) (W.mul_mem (W.div_mem (hu _ hi₁) (hd _ hi₁)) (hd i hi))) ?_ ?_ ?_
    · simp only [div_mul_cancel₀ _ (sub_ne_zero.2 (Ne.symm hf)), sub_self]
    · rw [v957874, h3, h5, mul_zero, sub_zero]
    · rwa [v957874, w911673, mul_zero, sub_zero]
  · exact key i₀ h0 _ hd (by simp only [hu0, map_one, sub_self]) h5 w911673

lemma v467982 {L ι : Type} [Field L] (S : Set (L →+* L)) (W E : Subfield L) (hW : ∀ σ ∈ S, ∀ a ∈ W, σ a ∈ W) (hE : E ≤ W)
    (hF : ∀ a ∈ W, (∀ σ ∈ S, σ a = a) → a ∈ E) (v : ι → L) (w573381 : ∀ σ ∈ S, ∀ i, σ (v i) = v i) (w : L) (hw : w ∈ W)
    (s : Finset ι) : ∀ p q : ι → L, (∀ i ∈ s, p i ∈ E ∧ q i ∈ E) → ∑ i ∈ s, p i * v i = w * ∑ i ∈ s, q i * v i →
      ∑ i ∈ s, q i * v i ≠ 0 → w ∈ E := by
  classical
  induction s using Finset.eraseInduction with
  | H s ih =>
  intro p q h h1 h2
  obtain ⟨i₀, h0, w713276⟩ := Finset.exists_ne_zero_of_sum_ne_zero h2
  by_cases h3 : p i₀ - w * q i₀ = 0
  · rw [eq_div_of_mul_eq (left_ne_zero_of_mul w713276) (sub_eq_zero.1 h3).symm]
    exact E.div_mem (h _ h0).1 (h _ h0).2
  have e0 : ∀ u : ι → L, ∑ i ∈ s, u i * (if i = i₀ then 1 else 0) = u i₀ := fun u => by simp [h0]
  obtain ⟨c, hc, h4, h5⟩ := w704094 S W hW v (fun i => if i = i₀ then 1 else 0) w573381 s (fun i => p i - w * q i)
    (fun i hi => W.sub_mem (hE (h i hi).1) (W.mul_mem hw (hE (h i hi).2))) (by rw [v957874, h1, sub_self]) (by rwa [e0])
  rw [e0] at h5
  have hc' : ∀ i ∈ s, c i ∈ E := fun i hi => hF _ (hc i hi).1 (hc i hi).2
  have e1 : ∀ u : ι → L, ∑ i ∈ s.erase i₀, (u i - u i₀ / c i₀ * c i) * v i = ∑ i ∈ s, u i * v i := fun u => by
    rw [Finset.sum_erase s (by rw [div_mul_cancel₀ _ h5, sub_self, zero_mul]), v957874, h4, mul_zero, sub_zero]
  refine ih i₀ h0 (fun i => p i - p i₀ / c i₀ * c i) (fun i => q i - q i₀ / c i₀ * c i) (fun i hi => ?_)
    (by rwa [e1, e1]) (by rwa [e1])
  have hi' := Finset.mem_of_mem_erase hi
  exact ⟨E.sub_mem (h i hi').1 (E.mul_mem (E.div_mem (h _ h0).1 (hc' _ h0)) (hc' i hi')),
    E.sub_mem (h i hi').2 (E.mul_mem (E.div_mem (h _ h0).2 (hc' _ h0)) (hc' i hi'))⟩

lemma ext1 {R F F' : Type} [CommRing R] [IsDomain R] [Field F] [Field F'] [IsAlgClosed F'] [Algebra R F] [FaithfulSMul R F]
    [Algebra.IsAlgebraic R F] (g : R →+* F') (hg : Function.Injective g) : ∃ s : F →+* F', ∀ r, s (algebraMap R F r) = g r := by
  let _ := g.toAlgebra
  have : FaithfulSMul R F' := (faithfulSMul_iff_algebraMap_injective R F').2 hg
  exact ⟨(IsAlgClosed.lift : F →ₐ[R] F'), (IsAlgClosed.lift : F →ₐ[R] F').commutes⟩

lemma w307637 {A F ι : Type} [Field A] [Field F] [IsAlgClosed F] [Algebra A F] (x : ι → F) (hx : IsTranscendenceBasis A x)
    (θ : MvPolynomial ι A →+* MvPolynomial ι A) (hθ : Function.Injective θ) :
    ∃ s : F →+* F, ∀ p, s (MvPolynomial.aeval x p) = MvPolynomial.aeval x (θ p) := by
  have := hx.isAlgebraic
  obtain ⟨s, hs⟩ := ext1 (F := F) ((MvPolynomial.aeval x : MvPolynomial ι A →ₐ[A] F).toRingHom.comp
    (θ.comp hx.1.aevalEquiv.symm.toRingEquiv.toRingHom)) fun _ _ h =>
      hx.1.aevalEquiv.symm.injective (hθ (algebraicIndependent_iff_injective_aeval.1 hx.1 h))
  refine ⟨s, fun p => ?_⟩
  rw [← hx.1.algebraMap_aevalEquiv p, hs]
  simp

lemma v062926 {k F : Type} [Field k] [CharZero k] [Field F] [IsAlgClosed F] [Algebra k F] (a : F)
    (h : ∀ s : F →ₐ[k] F, s a = a) : ∃ c, algebraMap k F c = a := by
  by_cases ha : IsAlgebraic k a
  · obtain ⟨ι, x, hx⟩ := exists_isTranscendenceBasis' (algebraicClosure k F) F
    have h1 : (⟨a, mem_algebraicClosure_iff.2 ha⟩ : algebraicClosure k F) ∈ (⊥ : IntermediateField k _) := by
      refine (InfiniteGalois.mem_bot_iff_fixed _).2 fun σ => Subtype.ext ?_
      obtain ⟨s, hs⟩ := w307637 x hx (MvPolynomial.map σ.toRingEquiv.toRingHom) (MvPolynomial.map_injective _ σ.injective)
      have h2 : ∀ b : algebraicClosure k F, s b = σ b := fun b => by simpa using hs (MvPolynomial.C b)
      rw [← h2]
      exact h ⟨s, fun c => (h2 (algebraMap k _ c)).trans (congrArg Subtype.val (σ.commutes c))⟩
    obtain ⟨c, hc⟩ := IntermediateField.mem_bot.1 h1
    exact ⟨c, congrArg Subtype.val hc⟩
  · have : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
    obtain ⟨t, ht, hx⟩ := exists_isTranscendenceBasis_superset (R := k) (s := {a})
      ((algebraicIndependent_singleton_iff (⟨a, rfl⟩ : ({a} : Set F))).2 ha)
    let θ : MvPolynomial t k →ₐ[k] MvPolynomial t k := MvPolynomial.aeval fun i => -MvPolynomial.X i
    have hθ : θ.comp θ = AlgHom.id k _ := MvPolynomial.algHom_ext fun i => by simp [θ]
    obtain ⟨s, hs⟩ := w307637 _ hx θ.toRingHom (Function.LeftInverse.injective (g := θ) (AlgHom.congr_fun hθ))
    have h2 : s a = -a := by simpa [θ] using hs (MvPolynomial.X ⟨a, ht rfl⟩)
    have h3 : s a = a := h ⟨s, fun c => by simpa [θ] using hs (MvPolynomial.C c)⟩
    exact ⟨0, by rw [map_zero, CharZero.neg_eq_self_iff.1 (h2.symm.trans h3)]⟩

section
variable {k F L K : Type} [Field k] [Field F] [Field L] [Field K] [Algebra k F] [Algebra F L] [Algebra k L] [Algebra k K]
  [IsScalarTower k F L]

lemma v797687 (j : K →ₐ[k] L) (t : Set K) (a : K) (ha : a ∈ adjoin k t) : j a ∈ adjoin F (j '' t) := by
  have h1 : adjoin k (j '' t) ≤ (adjoin F (j '' t)).restrictScalars k := adjoin_le_iff.2 (subset_adjoin F _)
  rw [← adjoin_map] at h1
  exact h1 ⟨a, ha, rfl⟩

omit [Algebra k F] [IsScalarTower k F L] in
lemma rep (j : K →ₐ[k] L) (hg : adjoin F (range j) = ⊤) (w : L) : ∃ (s : Finset K) (p q : K → F),
    ∑ x ∈ s, algebraMap F L (p x) * j x = w * ∑ x ∈ s, algebraMap F L (q x) * j x ∧
      ∑ x ∈ s, algebraMap F L (q x) * j x ≠ 0 := by
  classical
  have h1 : ∀ a ∈ Algebra.adjoin F (range j), ∃ c : K →₀ F, ∀ s, c.support ⊆ s → ∑ x ∈ s, algebraMap F L (c x) * j x = a := by
    intro a ha
    have h2 : a ∈ Submodule.span F (range j) := by
      have h3 : (Submonoid.closure (range j) : Set L) = range j :=
        congrArg SetLike.coe (Submonoid.closure_eq (MonoidHom.mrange j))
      rw [← h3, ← Algebra.adjoin_eq_span]
      exact ha
    obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 h2
    refine ⟨c, fun s hs => ?_⟩
    rw [Finsupp.sum_of_support_subset c hs (fun i a => a • j i) fun i _ => zero_smul _ _]
    simp only [Algebra.smul_def]
  obtain ⟨a, ha, b, hb, h2, h3⟩ : ∃ a ∈ Algebra.adjoin F (range j), ∃ b ∈ Algebra.adjoin F (range j), a = w * b ∧ b ≠ 0 := by
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_adjoin_iff_div.1 (hg.ge (mem_top (x := w)))
    by_cases h : b = 0
    · exact ⟨0, zero_mem _, 1, one_mem _, by rw [h, div_zero, zero_mul], one_ne_zero⟩
    · exact ⟨a, ha, b, hb, (div_mul_cancel₀ a h).symm, h⟩
  obtain ⟨p, hp⟩ := h1 a ha
  obtain ⟨q, hq⟩ := h1 b hb
  refine ⟨p.support ∪ q.support, p, q, ?_⟩
  rw [hp _ Finset.subset_union_left, hq _ Finset.subset_union_right]
  exact ⟨h2, h3⟩

lemma w981437 (E : IntermediateField F L) (T : Set E) (h : adjoin F (Subtype.val '' T) = E) : adjoin F T = ⊤ := by
  apply IntermediateField.map_injective E.val
  rw [adjoin_map, ← AlgHom.fieldRange_eq_map, fieldRange_val]
  exact h

lemma v977736 (j : K →ₐ[k] L) (hg : adjoin F (range j) = ⊤)
    (hl : ∀ (ι : Type) (ψ : ι → K), LinearIndependent k ψ → LinearIndependent F (j ∘ ψ)) :
    Algebra.trdeg F L = Algebra.trdeg k K := by
  obtain ⟨ι, x, hx⟩ := exists_isTranscendenceBasis' k K
  have h1 : AlgebraicIndependent F (j ∘ x) := by
    have h2 := hl _ _ ((MvPolynomial.basisMonomials ι k).linearIndependent.map' (MvPolynomial.aeval x).toLinearMap
      (LinearMap.ker_eq_bot.2 hx.1))
    refine LinearMap.injective_of_linearIndependent (f := (MvPolynomial.aeval (j ∘ x)).toLinearMap)
      (MvPolynomial.basisMonomials ι F).span_eq ?_
    convert h2 using 1
    funext m
    simp [MvPolynomial.aeval_monomial, map_finsuppProd]
  have h3 : ∀ a : K, IsAlgebraic (adjoin F (range (j ∘ x))) (j a) := fun a =>
    (hx.isAlgebraic_field.isAlgebraic a).ringHom_of_comp_eq
      (((j : K →+* L).comp (algebraMap (adjoin k (range x)) K)).codRestrict (adjoin F (range (j ∘ x))) fun b => by
        rw [range_comp]
        exact v797687 j _ _ b.2) (j : K →+* L) (RingHom.injective _) rfl
  have h4 : adjoin F (range j) ≤ (algebraicClosure (adjoin F (range (j ∘ x))) L).restrictScalars F :=
    adjoin_le_iff.2 (range_subset_iff.2 fun a => mem_algebraicClosure_iff.2 (h3 a))
  have h5 : IsTranscendenceBasis F (j ∘ x) := h1.isTranscendenceBasis_iff_isAlgebraic.2
    (isAlgebraic_adjoin_iff_top.1 ⟨fun a => mem_algebraicClosure_iff.1 (h4 (hg.ge (mem_top (x := a))))⟩)
  rw [← h5.cardinalMk_eq_trdeg, hx.cardinalMk_eq_trdeg]

lemma v537254 [CharZero k] [IsAlgClosed F] (j : K →ₐ[k] L) (hg : adjoin F (range j) = ⊤)
    (he : ∀ s : F →ₐ[k] F, ∃ α : L →ₐ[k] L, (∀ a, α (j a) = j a) ∧ ∀ c, α (algebraMap F L c) = algebraMap F L (s c))
    (hfg : ∀ C : IntermediateField k K, C.FG) (W : IntermediateField F L) :
    ∃ (C : IntermediateField k K) (ι : Type) (_ : Finite ι) (α : ι → L →+* L),
      (∀ i, ∃ s : F →+* F, ∀ c, α i (algebraMap F L c) = algebraMap F L (s c)) ∧
        ⨆ i, adjoin F (α i '' W) = adjoin F (j '' C) ∧ W ≤ adjoin F (j '' C) := by
  classical
  let S : Set (L →+* L) := {α | (∀ a, α (j a) = j a) ∧ ∃ s : F →+* F, ∀ c, α (algebraMap F L c) = algebraMap F L (s c)}
  have hK : ∀ w, (∀ σ ∈ S, σ w = w) → ∃ a, j a = w := by
    intro w hw
    obtain ⟨s, p, q, h1, h2⟩ := rep j hg w
    obtain ⟨c, hc, h3, h4⟩ := w704094 S (algebraMap F L).fieldRange
      (by
        rintro σ ⟨-, t, ht⟩ _ ⟨c, rfl⟩
        exact ⟨t c, (ht c).symm⟩)
      (fun i : K ⊕ K => j (i.elim id 0) - w * j (i.elim 0 id)) (fun i => j (i.elim 0 id))
      (fun σ hσ i => by simp only [map_sub, map_mul, hσ.1, hw σ hσ]) (s.disjSum s) (fun i => algebraMap F L (i.elim p q))
      (fun i _ => ⟨_, rfl⟩)
      (by
        simp only [Finset.sum_disjSum, Sum.elim_inl, Sum.elim_inr, id, Pi.zero_apply, map_zero, mul_zero, sub_zero, zero_sub,
          mul_neg, Finset.sum_neg_distrib, h1, Finset.mul_sum, mul_left_comm w, add_neg_cancel])
      (by simpa only [Finset.sum_disjSum, Sum.elim_inl, Sum.elim_inr, id, Pi.zero_apply, map_zero, mul_zero,
        Finset.sum_const_zero, zero_add] using h2)
    have h5 : ∀ i ∈ s.disjSum s, c i ∈ j.fieldRange := fun i hi => by
      obtain ⟨⟨a, ha⟩, w911673⟩ := hc i hi
      obtain ⟨b, rfl⟩ := v062926 (k := k) a fun t => by
        obtain ⟨α, h7, w376869⟩ := he t
        refine (algebraMap F L).injective ?_
        rw [← w376869, ha]
        exact w911673 α ⟨h7, t, w376869⟩
      rw [← ha, ← IsScalarTower.algebraMap_apply]
      exact j.fieldRange.algebraMap_mem b
    simp only [mul_sub, Finset.sum_sub_distrib, mul_left_comm _ w, ← Finset.mul_sum] at h3
    rw [eq_div_of_mul_eq h4 (sub_eq_zero.1 h3).symm]
    exact j.fieldRange.div_mem (sum_mem fun i hi => mul_mem (h5 i hi) ⟨_, rfl⟩) (sum_mem fun i hi => mul_mem (h5 i hi) ⟨_, rfl⟩)
  let W' : IntermediateField F L := ⨆ α : S, adjoin F (α.1 '' W)
  have hle : ∀ α ∈ S, ∀ a ∈ W, α a ∈ W' := fun α hα a ha =>
    le_iSup (fun α : S => adjoin F (α.1 '' W)) ⟨α, hα⟩ (subset_adjoin F _ ⟨a, ha, rfl⟩)
  have hst : ∀ σ ∈ S, ∀ a ∈ W'.toSubfield, σ a ∈ W'.toSubfield := by
    rintro σ ⟨h1, t, ht⟩
    have h2 : W' ≤ (W'.toSubfield.comap σ).toIntermediateField fun c => by
        rw [Subfield.mem_comap, ht]
        exact W'.algebraMap_mem _ := by
      refine iSup_le fun β => adjoin_le_iff.2 ?_
      rintro _ ⟨a, ha, rfl⟩
      obtain ⟨β, h3, u, hu⟩ := β
      exact hle (σ.comp β) ⟨fun b => by rw [RingHom.comp_apply, h3, h1], t.comp u, fun c => by
        rw [RingHom.comp_apply, hu, ht, RingHom.comp_apply]⟩ a ha
    exact fun a ha => h2 ha
  let C : IntermediateField k K := (W'.restrictScalars k).comap j
  have hE : adjoin F (j '' C) ≤ W' := adjoin_le_iff.2 (by
    rintro _ ⟨a, ha, rfl⟩
    exact ha)
  have w745764 : W' ≤ adjoin F (j '' C) := fun w hw => by
    obtain ⟨s, p, q, h1, h2⟩ := rep j hg w
    refine v467982 S W'.toSubfield (adjoin F (j '' C)).toSubfield hst hE (fun a ha h => ?_) j (fun σ hσ => hσ.1) w hw s _ _
      (fun i _ => ⟨(adjoin F (j '' C)).algebraMap_mem _, (adjoin F (j '' C)).algebraMap_mem _⟩) h1 h2
    obtain ⟨b, rfl⟩ := hK a h
    exact subset_adjoin F _ ⟨b, ha, rfl⟩
  obtain ⟨t, ht⟩ := hfg C
  choose T hT using fun a : t => exists_finset_of_mem_iSup (show j a ∈ W' from ht.le (subset_adjoin k _ a.2))
  refine ⟨C, Σ a : t, T a, inferInstance, fun i => i.2.1.1, fun i => i.2.1.2.2, le_antisymm
    (iSup_le fun i => (le_iSup (fun α : S => adjoin F (α.1 '' W)) i.2.1).trans w745764) (adjoin_le_iff.2 ?_),
    fun a ha => w745764 (hle (RingHom.id L) ⟨fun _ => rfl, RingHom.id F, fun _ => rfl⟩ a ha)⟩
  rintro _ ⟨a, ha, rfl⟩
  refine adjoin_le_iff.2 ?_ (v797687 (F := F) j t a (ht.ge ha))
  rintro _ ⟨b, hb, rfl⟩
  exact (iSup₂_le fun β hβ => le_iSup (fun i : Σ a : t, T a => adjoin F (i.2.1.1 '' W)) ⟨⟨b, hb⟩, β, hβ⟩ :
    ⨆ β ∈ T ⟨b, hb⟩, adjoin F (β.1 '' W) ≤ _) (hT ⟨b, hb⟩)

lemma v163401 {A : Type} [Field A] (f : A →+* L) (T : Set L) (h : range f = T) :
    ∃ β : A →+* adjoin F T, (∀ a, (β a : L) = f a) ∧ adjoin F (range β) = ⊤ := by
  subst h
  refine ⟨f.codRestrict _ fun a => subset_adjoin F _ ⟨a, rfl⟩, fun _ => rfl, w981437 _ _ ?_⟩
  rw [← range_comp]
  rfl

lemma w412853 (α : L →+* L) (W : IntermediateField F L) :
    ∃ β : W →+* adjoin F (α '' W), (∀ a, (β a : L) = α a) ∧ adjoin F (range β) = ⊤ :=
  v163401 (α.comp (algebraMap W L)) _ (image_eq_range _ _).symm

lemma w057779 (j : K →ₐ[k] L) (hl : ∀ (ι : Type) (ψ : ι → K), LinearIndependent k ψ → LinearIndependent F (j ∘ ψ))
    (C : IntermediateField k K) : ∃ j' : C →ₐ[k] adjoin F (j '' C), adjoin F (range j') = ⊤ ∧
      Algebra.trdeg F (adjoin F (j '' C)) = Algebra.trdeg k C := by
  obtain ⟨β, h1, h2⟩ := v163401 (F := F) ((j : K →+* L).comp (algebraMap C K)) (j '' C) (image_eq_range _ _).symm
  let j' : C →ₐ[k] adjoin F (j '' C) := ⟨β, fun c => Subtype.ext ((h1 _).trans (j.commutes c))⟩
  refine ⟨j', h2, v977736 j' h2 fun ι ψ h => LinearIndependent.of_comp (adjoin F (j '' C)).val.toLinearMap ?_⟩
  convert hl ι _ (h.map' C.val.toLinearMap (LinearMap.ker_eq_bot.2 Subtype.val_injective)) using 1
  exact funext fun i => h1 (ψ i)

lemma w077518 (j : K →ₐ[k] L) (hg : adjoin F (range j) = ⊤) (h : (⊤ : IntermediateField k K).FG) :
    (⊤ : IntermediateField F L).FG := by
  obtain ⟨t, ht⟩ := h
  have h1 : adjoin F (j '' t) = ⊤ := top_le_iff.1 (hg.ge.trans (adjoin_le_iff.2 (range_subset_iff.2 fun a =>
    v797687 j t a (ht.ge mem_top))))
  rw [← h1]
  exact fg_adjoin_of_finite (t.finite_toSet.image j)

lemma w735673 (E : IntermediateField F L) (hg : E = ⊤) : Algebra.IsAlgebraic E L :=
  ⟨fun a => isAlgebraic_algebraMap (⟨a, hg.ge mem_top⟩ : E)⟩

lemma w511741 (C : IntermediateField k K) (h : C.FG) : (⊤ : IntermediateField k C).FG := fg_top_iff.2 (essFiniteType_iff.2 h)
end

end w803620.w465195
