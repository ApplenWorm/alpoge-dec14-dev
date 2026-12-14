import P.M25736

noncomputable section

namespace w439130.w893729.Scheme

open Module w902588 NumberField w848704 IsLocalRing
open scoped Classical TensorProduct

namespace w181944

theorem v927822 {O M B : Type} [CommRing O] [IsDomain O] [IsPrincipalIdealRing O] [AddCommGroup M] [Module O M]
    [AddCommGroup B] [Module O B] [IsTorsionFree O B] (t t' : M ⊗[O] B) : ∃ (k : ℕ) (e : Fin k → B) (c c' : Fin k → M),
      LinearIndependent O e ∧ t = ∑ i, c i ⊗ₜ e i ∧ t' = ∑ i, c' i ⊗ₜ e i := by
  obtain ⟨S, rfl⟩ := TensorProduct.exists_finset t
  obtain ⟨S', rfl⟩ := TensorProduct.exists_finset t'
  let N : Submodule O B := Submodule.span O ((S ∪ S').image Prod.snd : Finset B)
  have : Module.Finite O N := Module.Finite.span_of_finite O (Finset.finite_toSet _)
  let e := Module.finBasis O N
  have h : ∀ R ⊆ S ∪ S', ∃ c : Fin (finrank O N) → M, ∑ p ∈ R, p.1 ⊗ₜ[O] p.2 = ∑ i, c i ⊗ₜ (e i : B) := by
    intro R hR
    have m : ∀ p : R, p.1.2 ∈ N := fun p => Submodule.subset_span (Finset.mem_image_of_mem _ (hR p.2))
    refine ⟨fun i => ∑ p : R, e.repr ⟨_, m p⟩ i • p.1.1, ?_⟩
    simp only [TensorProduct.sum_tmul, TensorProduct.smul_tmul]
    rw [Finset.sum_comm, ← Finset.sum_coe_sort]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← TensorProduct.tmul_sum]
    congr 1
    have := congrArg N.subtype (e.sum_repr ⟨_, m p⟩)
    rw [map_sum] at this
    exact this.symm
  obtain ⟨c, hc⟩ := h S Finset.subset_union_left
  obtain ⟨c', hc'⟩ := h S' Finset.subset_union_right
  exact ⟨_, _, c, c', e.linearIndependent.map' N.subtype N.ker_subtype, hc, hc'⟩

section

variable {O A : Type} [CommRing O] [IsLocalRing O] [CommRing A] [IsLocalRing A] [Algebra O A]

theorem v105279 [IsLocalHom (algebraMap O A)] {π : O} (hπ : maximalIdeal O = Ideal.span {π}) {ϖ : A}
    (hϖ : ϖ ∈ maximalIdeal A) {N : ℕ} (a : Fin N → A) (j : Fin N) (ha : IsUnit (a j)) : ∃ c : Fin N → O, IsUnit (c j) ∧
      ∀ (B : Type) [CommRing B] [Algebra O B] (g : Fin N → B),
        ∑ i, a i ⊗ₜ[O] g i ∈ Ideal.span {ϖ ⊗ₜ[O] (1 : B)} → ∃ b, ∑ i, c i • g i = π • b := by
  obtain ⟨l, hl⟩ := Module.Projective.exists_dual_ne_zero (ResidueField O) ((residue_ne_zero_iff_isUnit _).2 ha)
  choose c hc using fun i => residue_surjective (l (residue A (a i)))
  refine ⟨c, (residue_ne_zero_iff_isUnit _).1 (hc j ▸ hl), fun B _ _ g hg => ?_⟩
  let I : Ideal B := Ideal.span {algebraMap O B π}
  let r : ResidueField O →ₐ[O] B ⧸ I := Ideal.Quotient.liftₐ _ (Algebra.ofId O _) fun x hx => by
    obtain ⟨y, rfl⟩ := Ideal.mem_span_singleton'.1 (hπ ▸ hx)
    exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton'.2 ⟨algebraMap O B y, (map_mul _ _ _).symm⟩)
  let u : A →ₗ[O] B ⧸ I := r.toLinearMap ∘ₗ l.restrictScalars O ∘ₗ (IsScalarTower.toAlgHom O A (ResidueField A)).toLinearMap
  let Λ : A ⊗[O] B →ₗ[O] B ⧸ I := LinearMap.mul' O _ ∘ₗ TensorProduct.map u (Ideal.Quotient.mkₐ O I).toLinearMap
  have h1 : ∀ x b, Λ (x ⊗ₜ b) = r (l (residue A x)) * Ideal.Quotient.mk I b := fun _ _ => rfl
  have h2 : ∀ t, Λ (t * ϖ ⊗ₜ 1) = 0 := fun t => by
    induction t with
    | tmul x b => rw [Algebra.TensorProduct.tmul_mul_tmul, h1, map_mul, (residue_eq_zero_iff ϖ).2 hϖ]; simp
    | add x y hx hy => rw [add_mul, map_add, hx, hy, add_zero]
  obtain ⟨t, ht⟩ := Ideal.mem_span_singleton'.1 hg
  have h3 : Ideal.Quotient.mk I (∑ i, c i • g i) = 0 := by
    rw [← h2 t, ht, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [h1, ← hc, Algebra.smul_def, map_mul]
    rfl
  obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.1 (Ideal.Quotient.eq_zero_iff_mem.1 h3)
  exact ⟨b, by rw [← hb, Algebra.smul_def, mul_comm]⟩

omit [IsLocalRing O] in
theorem v115335 {ϖ : A} (hϖ : maximalIdeal A = Ideal.span {ϖ}) (B : Type) [CommRing B] [Algebra O B]
    [_root_.IsReduced (ResidueField A ⊗[O] B)] : (Ideal.span {ϖ ⊗ₜ[O] (1 : B)}).IsRadical := by
  have h := Algebra.TensorProduct.rTensor_ker (R := O) (C := B) (IsScalarTower.toAlgHom O A (ResidueField A)) residue_surjective
  have h' : RingHom.ker (IsScalarTower.toAlgHom O A (ResidueField A)) = Ideal.span {ϖ} := hϖ ▸ ker_residue
  rw [h', Ideal.map_span, Set.image_singleton, Algebra.TensorProduct.includeLeft_apply] at h
  rw [← h]
  rintro x ⟨n, hn⟩
  rw [RingHom.mem_ker, map_pow] at hn
  exact IsNilpotent.eq_zero ⟨n, hn⟩

end

theorem ring (co : v442897) {k K T : Type} [Field k] [Field K] [Algebra k K] [CommRing T] [IsNoetherianRing T]
    (f : T →+* K) (hf : Function.Injective f) {ϖ h : T} (h0 : ϖ ≠ 0) (hr : (Ideal.span {ϖ}).IsRadical)
    (hh : h ∉ Ideal.span {ϖ}) (δ : Derivation k K K) (hδ : ∀ t, ∃ s, δ (f t) = f s) (hϖ : δ (f ϖ) = 0) :
    ∃ (K' : Subfield K) (W : ValuationSubring K') (m : ∀ t, f t ∈ K'), (∀ u ∈ K', ∃ s t, f s / f t = u) ∧
      (∀ t, ⟨f t, m t⟩ ∈ W) ∧ ⟨f ϖ, m ϖ⟩ ∈ W.nonunits ∧ (⟨f h, m h⟩ : K')⁻¹ ∈ W ∧
        ∀ u ∈ K', ∃ y ∈ W, (y : K) = δ u / u := by
  let K' := Subfield.closure (f.range : Set K)
  have m : ∀ t, f t ∈ K' := fun t => Subfield.subset_closure ⟨t, rfl⟩
  have q : ∀ u ∈ K', ∃ s t, f s / f t = u := fun u hu => by
    obtain ⟨y, hy, z, hz, e⟩ := Subfield.mem_closure_iff.1 hu
    rw [Subring.closure_eq] at hy hz
    obtain ⟨⟨s, rfl⟩, t, rfl⟩ := And.intro hy hz
    exact ⟨s, t, e⟩
  let g : T →+* K' := f.codRestrict K' m
  have hg : Function.Injective g := fun a b e => hf (congrArg Subtype.val e)
  let e : T ≃+* g.range := .ofBijective g.rangeRestrict
    ⟨fun a b e => hg (congrArg Subtype.val e), g.rangeRestrict_surjective⟩
  have he : ∀ t, e t ∈ Ideal.span {e ϖ} ↔ t ∈ Ideal.span {ϖ} := fun t => by
    simp only [Ideal.mem_span_singleton, map_dvd_iff]
  have hr' : (Ideal.span {e ϖ}).IsRadical := fun x ⟨n, hn⟩ => by
    obtain ⟨t, rfl⟩ := e.surjective x
    exact (he t).2 (hr ⟨n, (he _).1 (by rwa [map_pow])⟩)
  obtain ⟨p, hp, w183322⟩ : ∃ p ∈ (Ideal.span {e ϖ}).minimalPrimes, e h ∉ p := by
    by_contra! c
    refine hh ((he h).1 (hr' ?_))
    rw [← Ideal.sInf_minimalPrimes]
    exact Ideal.mem_sInf.2 c
  have := hp.1.1
  obtain ⟨W, w247127, w187560, w850106, -⟩ := co K' g.range (e ϖ) p (isNoetherianRing_of_ringEquiv T e)
    (IsFractionRing.of_field _ _ fun u => by
      obtain ⟨s, t, e'⟩ := q u u.2
      exact ⟨e s, e t, Subtype.ext e'.symm⟩) (e.map_ne_zero_iff.2 h0) hr' hp
  have a1 : ∀ t, g t ∈ W := fun t => (w247127 _).2 ⟨e t, 1, p.one_notMem, (div_one _).symm⟩
  have a2 : ∀ t, e t ∉ p → (g t)⁻¹ ∈ W := fun t ht => (w247127 _).2 ⟨1, e t, ht, (one_div _).symm⟩
  refine ⟨K', W, m, q, a1, (w187560 (e ϖ)).2 (hp.1.2 (Ideal.mem_span_singleton_self _)), a2 h w183322, fun u hu => ?_⟩
  rcases eq_or_ne u 0 with rfl | hu0
  · exact ⟨0, W.zero_mem, by simp⟩
  obtain ⟨n, hn⟩ := w850106 ⟨u, hu⟩ fun e => hu0 (congrArg Subtype.val e)
  obtain ⟨a, s, hs, e1⟩ := (w247127 _).1 ((W.valuation_le_one_iff _).1 hn.le)
  obtain ⟨a, rfl⟩ := e.surjective a
  obtain ⟨s, rfl⟩ := e.surjective s
  have ha : e a ∉ p := fun c => by
    have c1 := (W.mem_nonunits_iff).1 ((w187560 _).2 c)
    have c2 := (W.valuation_le_one_iff _).2 (a2 s hs)
    rw [e1, div_eq_mul_inv, map_mul] at hn
    exact (mul_lt_one_of_lt_of_le c1 c2).ne hn
  have n0 : ∀ t, e t ∉ p → f t ≠ 0 := fun t ht c => ht (by rw [hf (c.trans f.map_zero.symm), map_zero]; exact p.zero_mem)
  obtain ⟨a', ha'⟩ := hδ a
  obtain ⟨s', hs'⟩ := hδ s
  refine ⟨g a' * (g a)⁻¹ - g s' * (g s)⁻¹, sub_mem (mul_mem (a1 _) (a2 _ ha)) (mul_mem (a1 _) (a2 _ hs)), ?_⟩
  have e0 : f ϖ ^ n ≠ 0 := zpow_ne_zero _ fun c => h0 (hf (c.trans f.map_zero.symm))
  have e2 : u = f a / f s * f ϖ ^ n := (div_eq_iff e0).1 (congrArg Subtype.val e1)
  have := n0 a ha
  have := n0 s hs
  change f a' * (f a)⁻¹ - f s' * (f s)⁻¹ = _
  rw [e2, δ.leibniz, δ.leibniz_zpow, hϖ, δ.leibniz_div, ha', hs']
  simp only [smul_eq_mul, smul_zero, mul_zero, zero_add]
  field_simp

theorem v996365 {K₀ K : Type} [Field K₀] [Field K] [Algebra K₀ K] [Algebra w687479 K]
    (h : IntermediateField.adjoin w687479 (Set.range (algebraMap K₀ K)) = ⊤) (u : K) : ∃ Z : Finset w687479,
      ∀ K' : Subfield K, (∀ a, algebraMap K₀ K a ∈ K') → (∀ a ∈ Z, algebraMap w687479 K a ∈ K') → u ∈ K' := by
  have hu : u ∈ IntermediateField.adjoin w687479 (Set.range (algebraMap K₀ K)) := h ▸ IntermediateField.mem_top
  induction hu using IntermediateField.adjoin_induction with
  | mem x hx => obtain ⟨a, rfl⟩ := hx; exact ⟨∅, fun _ h _ => h a⟩
  | algebraMap x => exact ⟨{x}, fun _ _ h => h x (Finset.mem_singleton_self x)⟩
  | add x y _ _ hx hy =>
    obtain ⟨⟨Z, w512847⟩, Y, hY⟩ := And.intro hx hy
    exact ⟨Z ∪ Y, fun K' h h' => add_mem (w512847 K' h fun a c => h' a (Finset.mem_union_left _ c))
      (hY K' h fun a c => h' a (Finset.mem_union_right _ c))⟩
  | inv x _ hx => exact hx.imp fun Z w512847 K' h h' => inv_mem (w512847 K' h h')
  | mul x y _ _ hx hy =>
    obtain ⟨⟨Z, w512847⟩, Y, hY⟩ := And.intro hx hy
    exact ⟨Z ∪ Y, fun K' h h' => mul_mem (w512847 K' h fun a c => h' a (Finset.mem_union_left _ c))
      (hY K' h fun a c => h' a (Finset.mem_union_right _ c))⟩

theorem w952183 (v : AbsoluteValue w687479 ℝ) (h : ∀ n : ℕ, v n ≤ 1) : IsNonarchimedean v := fun a b =>
  have : IsUltrametricDist (WithAbs v) := IsUltrametricDist.isUltrametricDist_of_forall_norm_natCast_le_one fun n =>
    (congrArg v (map_natCast (WithAbs.equiv v) n)).trans_le (h n)
  IsUltrametricDist.norm_add_le_max (WithAbs.toAbs v a) (WithAbs.toAbs v b)

def v142819 (v : AbsoluteValue w687479 ℝ) (w573381 : IsNonarchimedean v) : ValuationSubring w687479 where
  carrier := {a | v a ≤ 1}
  mul_mem' ha hb := (v.map_mul _ _).trans_le (mul_le_one₀ ha (v.nonneg _) hb)
  one_mem' := v.map_one.le
  add_mem' ha hb := (w573381 _ _).trans (max_le ha hb)
  zero_mem' := v.map_zero.trans_le zero_le_one
  neg_mem' ha := (v.map_neg _).trans_le ha
  mem_or_inv_mem' a := (le_total (v a) 1).imp id fun h => (map_inv₀ v a).trans_le (inv_le_one_of_one_le₀ h)

end w181944

open w181944

theorem w269232 : w765835 := by
  intro w845117 co ga pr F K₀ _ _ _ _ hK K _ _ _ _ _ _ _ _ X d hadj hx hd O n B θ hO hp w N G hG v w573381 a U ha ⟨j, hj⟩
  have ind := (ga F K₀ hK K X d hadj hx hd).2.2
  have hna : IsNonarchimedean v := w952183 v fun n => map_natCast (algebraMap F w687479) n ▸ (w573381 n).2 (natCast_mem O n)
  choose Z w512847 using v996365 hadj
  let L := IntermediateField.adjoin F ((U.biUnion Z ∪ Finset.univ.image a : Finset w687479) : Set w687479)
  have : FiniteDimensional F L := IntermediateField.finiteDimensional_adjoin fun x _ =>
    ((Algebra.IsAlgebraic.isAlgebraic (R := ℚ) x).tower_top F).isIntegral
  have : NumberField L := .of_module_finite F L
  let A : ValuationSubring L := (v142819 v hna).comap (algebraMap L w687479)
  have hA : ∀ x : L, x ∈ A ↔ v x ≤ 1 := fun _ => Iff.rfl
  have w896754 : ∀ x : F, algebraMap F L x ∈ A ↔ x ∈ O := w573381
  have := (w845117 F O hO).1
  have := (w845117 L A fun c => hO (eq_top_iff.2 fun x _ => (w896754 x).1 (c ▸ ValuationSubring.mem_top _))).1
  let _ : Algebra O A := ((algebraMap F L).restrict O A fun x => (w896754 x).2).toAlgebra
  have unit : ∀ {E : Type} [Field E] (R : ValuationSubring E) (x : R), IsUnit x ↔ (x : E) ≠ 0 ∧ (x : E)⁻¹ ∈ R :=
    fun R x => Submonoid.isUnit_iff_and
  have : IsLocalHom (algebraMap O A) := ⟨fun x hx => by
    obtain ⟨h1, h2⟩ := (unit A _).1 hx
    exact (unit O x).2 ⟨(map_ne_zero (algebraMap F L)).1 h1, (w896754 _).1 (by rwa [map_inv₀])⟩⟩
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible O
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible A
  let a' : Fin N → A := fun i => ⟨⟨a i, IntermediateField.subset_adjoin _ _
    (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))⟩, ha i⟩
  obtain ⟨c, hc, hc'⟩ := v105279 hπ.maximalIdeal_eq (ϖ := ϖ) hϖ.not_isUnit a' j ((unit A _).2
    ⟨fun e => by simp [show a j = 0 from congrArg Subtype.val e] at hj,
      (hA _).2 (by change v (a j)⁻¹ ≤ 1; rw [map_inv₀, hj, inv_one])⟩)
  let g : ∀ i, Fin N → B i := fun i l => ⟨G l / θ i ^ w, by
    simpa [Pi.single_apply] using (hG.2.2 (Pi.single l 1)).1 (fun l' => by
      by_cases e : l' = l <;> simp [e]) i⟩
  have w837908 : (π : F) ≠ 0 := fun e => hπ.ne_zero (Subtype.ext e)
  obtain ⟨i, hi⟩ : ∃ i, ∑ l, a' l ⊗ₜ[O] g i l ∉ Ideal.span {ϖ ⊗ₜ[O] (1 : B i)} := by
    by_contra! h
    have h1 := (hG.2.2 fun l => c l / π).2 (fun i => ?_) j
    · refine hπ.not_isUnit (isUnit_of_mul_isUnit_right (x := ⟨_, h1⟩) ?_)
      rwa [show (⟨_, h1⟩ * π : O) = c j from Subtype.ext (div_mul_cancel₀ _ w837908)]
    obtain ⟨b, hb⟩ := hc' (B i) (g i) (h i)
    have h2 : ∑ l, (c l : F) • (G l / θ i ^ w) = (π : F) • (b : K₀) := by
      have := congrArg (B i).val hb
      rw [map_sum] at this
      exact this
    have h3 : (∑ l, ((c l : F) / π) • G l) / θ i ^ w = b := by
      rw [← inv_smul_smul₀ w837908 (b : K₀), ← h2, Finset.smul_sum, Finset.sum_div]
      exact Finset.sum_congr rfl fun l _ => by rw [smul_smul, smul_div_assoc, div_eq_inv_mul]
    exact h3 ▸ b.2
  have P := hp i
  let f₁ : A →ₐ[O] K := { (algebraMap w687479 K).comp ((algebraMap L w687479).comp A.subtype) with
    commutes' := fun x => (IsScalarTower.algebraMap_apply F w687479 K x).symm }
  let f₂ : B i →ₐ[O] K := { (algebraMap K₀ K).comp (B i).val.toRingHom with
    commutes' := fun x => (IsScalarTower.algebraMap_apply F K₀ K x).symm }
  let f := Algebra.TensorProduct.productMap f₁ f₂
  have hf : ∀ (x : A) (b : B i), f (x ⊗ₜ b) = ((x : L) : w687479) • algebraMap K₀ K b := fun x b =>
    (Algebra.smul_def _ _).symm
  have key : ∀ s t (y : w687479), f s = y • f t → t = 0 ∨ y ∈ L ∧ (y = 0 → s = 0) := by
    intro s t y e
    obtain ⟨k, u, x, x', hu, rfl, rfl⟩ := v927822 s t
    have h1 := ind k (fun l => u l) ((LinearIndependent.iff_fractionRing O F).1
      (hu.map' (B i).val.toLinearMap (LinearMap.ker_eq_bot.2 Subtype.val_injective)))
    simp only [map_sum, hf, Finset.smul_sum, smul_smul] at e
    have h2 := Fintype.linearIndependent_iffₛ.1 h1 _ _ e
    by_cases h3 : ∀ l, x' l = 0
    · exact Or.inl (by simp [h3])
    obtain ⟨l, hl⟩ := not_forall.1 h3
    refine Or.inr ⟨?_, fun w253539 => Finset.sum_eq_zero fun l _ => ?_⟩
    · rw [eq_div_of_mul_eq (fun c => hl (Subtype.ext (Subtype.ext c))) (h2 l).symm]
      exact div_mem (x l : L).2 (x' l : L).2
    · rw [show x l = 0 from Subtype.ext (Subtype.ext ((h2 l).trans (by rw [w253539, zero_mul]; rfl))), TensorProduct.zero_tmul]
  have inj : Function.Injective f := (injective_iff_map_eq_zero f).2 fun s hs =>
    (key s s 0 (by rw [hs, zero_smul])).elim id fun h => h.2 rfl
  have := P.fin
  have := P.w348245
  have := P.red (ResidueField A)
  have : IsNoetherianRing (A ⊗[O] B i) := Algebra.FiniteType.isNoetherianRing A _
  have w010263 : algebraMap K₀ K (θ i) ≠ 0 := (map_ne_zero _).2 P.ne
  have f1 : ∀ x : A, f (x ⊗ₜ 1) = algebraMap w687479 K (x : L) := fun x => by
    rw [hf, Algebra.smul_def, OneMemClass.coe_one, map_one, mul_one]
  obtain ⟨K', W, m, q, w247127, w187560, w850106, w392929⟩ := ring co (f : A ⊗[O] B i →+* K) inj (fun e => hϖ.ne_zero (Subtype.ext
      (Subtype.ext ((map_eq_zero (algebraMap w687479 K)).1 ((f1 ϖ).symm.trans (by rw [e, map_zero]))))))
    (v115335 hϖ.maximalIdeal_eq _) hi ((algebraMap K₀ K (θ i))⁻¹ • X.D) (fun t => by
      induction t with
      | tmul x b =>
        refine ⟨x ⊗ₜ ⟨_, P.w050415 b b.2⟩, ?_⟩
        simp only [RingHom.coe_coe, hf, Derivation.map_smul, Derivation.smul_apply, hd, map_div₀, smul_eq_mul]
        rw [div_eq_inv_mul]
      | add x y hx hy =>
        obtain ⟨⟨s, hs⟩, t, ht⟩ := And.intro hx hy
        exact ⟨s + t, by rw [map_add, map_add, hs, ht, map_add]⟩)
    (by rw [RingHom.coe_coe, f1, Derivation.map_algebraMap])
  have m1 : ∀ y, algebraMap K₀ K y ∈ K' := fun y => by
    obtain ⟨s, t, -, rfl⟩ := IsFractionRing.div_surjective (B i) y
    rw [map_div₀]
    exact div_mem (by simpa [hf] using m (1 ⊗ₜ s)) (by simpa [hf] using m (1 ⊗ₜ t))
  have w066881 : ∀ y ∈ L, algebraMap w687479 K y ∈ K' := fun y hy => by
    rcases A.mem_or_inv_mem ⟨y, hy⟩ with h | h
    · exact f1 ⟨_, h⟩ ▸ m _
    · rw [← inv_mem_iff, ← map_inv₀]
      exact f1 ⟨_, h⟩ ▸ m _
  obtain ⟨V, hV, hW⟩ := pr K K' W v (eq_top_iff.2 (hadj ▸ IntermediateField.adjoin.mono _ _ _
    (Set.range_subset_iff.2 m1))) hna fun y hy => by
      have hL : y ∈ L := by
        obtain ⟨s, t, e⟩ := q _ hy
        by_cases t0 : f t = 0
        · rw [RingHom.coe_coe, t0, div_zero, eq_comm, map_eq_zero] at e
          exact e ▸ L.zero_mem
        · exact ((key s t y (by rw [Algebra.smul_def, ← e]; exact (div_mul_cancel₀ _ t0).symm)).resolve_left
            fun c => t0 (by rw [c, map_zero])).1
      refine ⟨fun h => by_contra fun h' => ?_, fun h => by convert w247127 (⟨⟨y, hL⟩, h⟩ ⊗ₜ 1) using 2; exact (f1 ⟨⟨y, hL⟩, h⟩).symm⟩
      have w253539 : y ≠ 0 := fun c => h' (by simp [c])
      have h1 := (A.mem_or_inv_mem ⟨y, hL⟩).resolve_left h'
      have h2 : (⟨_, h1⟩ : A) ∈ Ideal.span {ϖ} := hϖ.maximalIdeal_eq ▸ fun c =>
        h' ((hA ⟨y, hL⟩).1 (by simpa using ((unit A _).1 c).2))
      obtain ⟨z, hz⟩ := Ideal.mem_span_singleton'.1 h2
      have h3 := mul_lt_one_of_lt_of_le (W.mem_nonunits_iff.1 w187560)
        ((W.valuation_le_one_iff _).2 (W.mul_mem _ _ (w247127 (z ⊗ₜ 1)) h))
      rw [← map_mul] at h3
      refine h3.ne ((congrArg W.valuation (Subtype.ext ?_)).trans (map_one _))
      have h4 : ((z : L) : w687479) * (ϖ : L) = y⁻¹ := congrArg (fun x : A => ((x : L) : w687479)) hz
      change f _ * (f _ * algebraMap w687479 K y) = 1
      rw [f1, f1, ← map_mul, ← map_mul, ← mul_assoc, mul_comm _ ((z : L) : w687479), h4, inv_mul_cancel₀ w253539, map_one]
  refine ⟨V, hV, fun u hu => ?_⟩
  obtain ⟨y, hy, e⟩ := w392929 u (w512847 u K' m1 fun x hx => w066881 x (IntermediateField.subset_adjoin _ _
    (Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨u, hu, hx⟩))))
  have h1 : f (∑ l, a' l ⊗ₜ g i l) = (∑ l, a l • algebraMap K₀ K (G l)) / algebraMap K₀ K (θ i) ^ w := by
    rw [map_sum, Finset.sum_div]
    exact Finset.sum_congr rfl fun l _ => by rw [hf, smul_div_assoc, ← map_pow, ← map_div₀]
  convert V.mul_mem _ _ (pow_mem ((hW _).2 hy) w) ((hW _).2 w850106) using 1
  change _ = _ * (f _)⁻¹
  rw [e, h1, Derivation.smul_apply, smul_eq_mul, mul_div_assoc, mul_pow, inv_div, inv_pow, mul_div_assoc',
    mul_right_comm, inv_mul_cancel₀ (pow_ne_zero _ w010263), one_mul]

end w439130.w893729.Scheme
