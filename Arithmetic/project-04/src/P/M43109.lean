import P.M11312
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace w955610
open MvPolynomial IntermediateField Filter E291425 ENNReal
noncomputable section

def w120331 {Ω : Type} [Field Ω] (V : ValuationSubring Ω) : Subring (Ω × Ω) where
  carrier := {p | p.1 ∈ V ∧ p.2 ∈ V ∧ V.valuation (p.1 - p.2) < 1}
  mul_mem' {a b} ha hb := ⟨V.mul_mem _ _ ha.1 hb.1, V.mul_mem _ _ ha.2.1 hb.2.1, by
    rw [show (a * b).1 - (a * b).2 = a.1 * (b.1 - b.2) + (a.1 - a.2) * b.2 by simp only [Prod.fst_mul, Prod.snd_mul]; ring]
    refine Valuation.map_add_lt _ ?_ ?_ <;> rw [map_mul]
    · exact (mul_le_of_le_one_left' ((V.valuation_le_one_iff _).2 ha.1)).trans_lt hb.2.2
    · exact (mul_le_of_le_one_right' ((V.valuation_le_one_iff _).2 hb.2.1)).trans_lt ha.2.2⟩
  add_mem' {a b} ha hb := ⟨V.add_mem _ _ ha.1 hb.1, V.add_mem _ _ ha.2.1 hb.2.1, by
    rw [Prod.fst_add, Prod.snd_add, add_sub_add_comm]; exact Valuation.map_add_lt _ ha.2.2 hb.2.2⟩
  one_mem' := ⟨V.one_mem, V.one_mem, by simp⟩
  zero_mem' := ⟨V.zero_mem, V.zero_mem, by simp⟩
  neg_mem' {a} ha := ⟨V.neg_mem _ ha.1, V.neg_mem _ ha.2.1, by
    rw [Prod.fst_neg, Prod.snd_neg, neg_sub_neg, Valuation.map_sub_swap]; exact ha.2.2⟩
theorem w271576 {Ω : Type} [Field Ω] {V : ValuationSubring Ω} {a b c : Ω} (h : V.valuation (a - b) < 1)
    (h' : V.valuation (b - c) < 1) : V.valuation (a - c) < 1 := by
  rw [← sub_add_sub_cancel a b c]; exact Valuation.map_add_lt _ h h'
theorem w366976 {Ω : Type} [Field Ω] {V : ValuationSubring Ω} {a b : Ω} (h : V.valuation (a - b) < 1) :
    V.valuation (b - a) < 1 := by rwa [Valuation.map_sub_swap]
theorem w149726 {ι k A B : Type} [CommRing k] [CommRing A] [CommRing B] [Algebra k A] [Algebra k B] (Γ : Subring (A × B))
    {y : ι → A} {z : ι → B} (h : ∀ i, (y i, z i) ∈ Γ) {P : MvPolynomial ι k}
    (hP : ∀ α, (algebraMap k A (P.coeff α), algebraMap k B (P.coeff α)) ∈ Γ) : (aeval y P, aeval z P) ∈ Γ := by
  have := w221077 Γ h (P := P) hP
  rwa [show aeval (fun i => (y i, z i)) P = (aeval y P, aeval z P) from
    Prod.ext (w397785 (RingHom.fst A B) _ fun _ => rfl) (w397785 (RingHom.snd A B) _ fun _ => rfl)] at this
theorem w010482 {A Ω : Type} [CommRing A] [Field Ω] (V : ValuationSubring Ω) (f : A →+* Ω) (hf : ∀ a, f a ∈ V) {r : Ω}
    (h : f.IsIntegralElem r) : r ∈ V := by
  obtain ⟨p, hp, h⟩ := h
  obtain ⟨y, rfl⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral (R := V) (K := Ω) (x := r)
    ⟨p.map (f.codRestrict V hf), hp.map _, by rw [Polynomial.eval₂_map]; exact h⟩
  exact y.2
theorem w586437 {A Ω : Type} [CommRing A] [CommRing Ω] (B : Subring Ω) (f : A →+* Ω) {χ : Polynomial A} (hm : χ.Monic)
    (hc : ∀ n, f (χ.coeff n) ∈ B) {a : Ω} (h : χ.eval₂ f a = 0) : IsIntegral B a := by
  obtain ⟨q, e, -, hq⟩ := Polynomial.lifts_and_natDegree_eq_and_monic (f := algebraMap B Ω) (p := χ.map f)
    ((Polynomial.lifts_iff_coeff_lifts _).2 fun n => ⟨⟨_, hc n⟩, (Polynomial.coeff_map f n).symm⟩) (hm.map f)
  exact ⟨q, hq, by rw [← Polynomial.eval_map, e, Polynomial.eval_map, h]⟩
theorem w121781 {Ω : Type} [CommRing Ω] {A B : Subring Ω} (h : ∀ b ∈ B, IsIntegral A b) {a : Ω} (ha : IsIntegral B a) :
    IsIntegral A a := by
  obtain ⟨p, hp, e⟩ := ha
  have : IsIntegral (integralClosure A Ω) a := w586437 (integralClosure A Ω).toSubring _ hp (fun n => h _ (p.coeff n).2) e
  exact isIntegral_trans a this
theorem w313838 {A Ω : Type} [CommRing A] [CommRing Ω] (f : A →+* Ω) {a : Ω} (h : IsIntegral f.range a) :
    f.IsIntegralElem a := by
  obtain ⟨p, hp, e⟩ := h
  obtain ⟨q, rfl, -, hq⟩ := Polynomial.lifts_and_natDegree_eq_and_monic (f := f.rangeRestrict)
    (Polynomial.map_surjective _ f.rangeRestrict_surjective p) hp
  exact ⟨q, hq, by rwa [Polynomial.eval₂_map] at e⟩
theorem w879741 {ι k Ω : Type} [CommRing k] [CommRing Ω] [Algebra k Ω] (y : ι → Ω) {a : Ω}
    (h : IsIntegral (Algebra.adjoin k (Set.range y)) a) : (aeval y : MvPolynomial ι k →ₐ[k] Ω).toRingHom.IsIntegralElem a := by
  rw [Algebra.adjoin_range_eq_range_aeval] at h
  exact w313838 _ h
theorem w916652 {A Ω ι : Type} [CommRing A] [IsDomain A] [IsIntegrallyClosed A] [IsNoetherianRing A] [Field Ω] [CharZero Ω]
    [Finite ι] (f : A →+* Ω) (inj : Function.Injective f) (w : ι → Ω) (hw : ∀ i, f.IsIntegralElem (w i)) :
    ∃ Z : Finset Ω, (∀ z ∈ Z, z ∈ Subfield.closure (Set.range f ∪ Set.range w) ∧ f.IsIntegralElem z) ∧
      ∀ r ∈ Subfield.closure (Set.range f ∪ Set.range w), f.IsIntegralElem r → r ∈ Subring.closure (Set.range f ∪ Z) := by
  classical
  letI : Algebra A Ω := f.toAlgebra
  obtain ⟨F, _, _, _, _, _⟩ : ∃ (F : Type) (_ : Field F) (_ : Algebra A F) (_ : IsFractionRing A F) (_ : Algebra F Ω),
      IsScalarTower A F Ω := by
    letI : Algebra (FractionRing A) Ω := (IsFractionRing.lift inj).toAlgebra
    exact ⟨FractionRing A, inferInstance, inferInstance, inferInstance, inferInstance,
      IsScalarTower.of_algebraMap_eq fun a => (IsFractionRing.lift_algebraMap inj a).symm⟩
  haveI : CharZero F := (algebraMap F Ω).charZero
  let L := adjoin F (Set.range w)
  haveI : FiniteDimensional F L := finiteDimensional_adjoin (by
    rintro _ ⟨i, rfl⟩; exact IsIntegral.tower_top (R := A) (hw i))
  have hL : Subfield.closure (Set.range f ∪ Set.range w) = L.toSubfield := by
    refine le_antisymm (Subfield.closure_mono (Set.union_subset_union_left _ ?_))
      (Subfield.closure_le.2 (Set.union_subset ?_ fun a ha => Subfield.subset_closure (.inr ha)))
    · rintro _ ⟨a, rfl⟩
      exact ⟨_, (IsScalarTower.algebraMap_apply A F Ω a).symm⟩
    · rintro _ ⟨c, rfl⟩
      obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective A c
      rw [map_div₀, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
      exact div_mem (Subfield.subset_closure (.inl ⟨a, rfl⟩)) (Subfield.subset_closure (.inl ⟨b, rfl⟩))
  obtain ⟨s, hs⟩ := (IsIntegralClosure.finite A F L (integralClosure A L)).fg_top
  rw [hL]
  refine ⟨s.image fun c => (c.1 : Ω), fun z hz => ?_, fun r hr hi => ?_⟩
  · obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 hz
    exact ⟨c.1.2, IsIntegral.map (L.val.restrictScalars A) c.2⟩
  · suffices ∀ c ∈ Submodule.span A (s : Set (integralClosure A L)),
        (c.1 : Ω) ∈ Subring.closure (Set.range f ∪ (s.image fun c => (c.1 : Ω) : Finset Ω)) from
      this ⟨⟨r, hr⟩, (isIntegral_algHom_iff (L.val.restrictScalars A) Subtype.val_injective).1 hi⟩ (hs.ge trivial)
    intro c hc
    induction hc using Submodule.span_induction with
    | mem c hc => exact Subring.subset_closure (.inr (Finset.mem_image_of_mem _ hc))
    | zero => exact zero_mem _
    | add a b _ _ ha hb => exact add_mem ha hb
    | smul a c _ hc => exact mul_mem (Subring.subset_closure (.inl ⟨a, rfl⟩)) hc
theorem w135724 {I F : Type} (U : Ultrafilter I) (f : I → F) {s : Set F} (hs : s.Finite) (h : ∀ i, f i ∈ s) :
    ∃ c, ∀ᶠ i in U, f i = c := by
  obtain ⟨c, -, hc⟩ := (Ultrafilter.eventually_exists_mem_iff hs (f := U) (P := fun c i => f i = c)).1
    (Eventually.of_forall fun i => ⟨_, h i, rfl⟩)
  exact ⟨c, hc⟩
theorem w841568 {F Ω : Type} [Field F] [Field Ω] [Algebra F Ω] [Algebra.IsAlgebraic F Ω] (U : Ultrafilter ℕ)
    (g : ℕ → Ω →ₐ[F] Ω) : ∃ G : Ω ≃ₐ[F] Ω, ∀ a, ∀ᶠ u in U, g u a = G a := by
  choose G hG using fun a => w135724 U (fun u => g u a) ((minpoly F a).rootSet_finite Ω) fun u =>
    Polynomial.mem_rootSet.2 ⟨minpoly.ne_zero (Algebra.IsIntegral.isIntegral a), by
      rw [Polynomial.aeval_algHom_apply, minpoly.aeval, map_zero]⟩
  have h : ∀ a b c, ∃ u, g u a = G a ∧ g u b = G b ∧ g u c = G c := fun a b c => ((hG a).and ((hG b).and (hG c))).exists
  let G' : Ω →ₐ[F] Ω :=
    { toFun := G
      map_one' := by obtain ⟨u, h, -⟩ := h 1 1 1; rw [← h, map_one]
      map_zero' := by obtain ⟨u, h, -⟩ := h 0 0 0; rw [← h, map_zero]
      map_mul' := fun a b => by obtain ⟨u, h1, h2, h3⟩ := h a b (a * b); rw [← h1, ← h2, ← h3, map_mul]
      map_add' := fun a b => by obtain ⟨u, h1, h2, h3⟩ := h a b (a + b); rw [← h1, ← h2, ← h3, map_add]
      commutes' := fun c => by obtain ⟨u, h, -⟩ := h (algebraMap F Ω c) 0 0; rw [← h, AlgHom.commutes] }
  exact ⟨AlgEquiv.ofBijective G' (Algebra.IsAlgebraic.algHom_bijective G'), hG⟩
theorem w122101 {α β : Type} {s : Set α} {t : Set β} (f : α → β) (h : ∀ a ∈ s, f a ∈ t) {N M : ℕ}
    (hN : ∀ b, {a | a ∈ s ∧ f a = b}.encard ≤ N) (hM : t.encard ≤ M) : s.encard ≤ (N * M : ℕ) := by
  classical
  lift t to Finset β using Set.finite_of_encard_le_coe hM
  lift s to Finset α using (t.finite_toSet.biUnion fun b _ => Set.finite_of_encard_le_coe (hN b)).subset
    fun a ha => Set.mem_biUnion (h a ha) ⟨ha, rfl⟩
  rw [Set.encard_coe_eq_coe_finsetCard, Nat.cast_le] at hM ⊢
  refine (Finset.card_le_mul_card_image_of_maps_to h N fun b _ => ?_).trans (Nat.mul_le_mul_left N hM)
  rw [← Nat.cast_le (α := ℕ∞), ← Set.encard_coe_eq_coe_finsetCard, Finset.coe_filter]
  exact hN b
theorem w161984 {ι k Ω L : Type} [Field k] [Field Ω] [Field L] [Algebra k Ω] [Algebra k L] {y : ι → Ω} {z : ι → L}
    (h : w001567 k y ≤ w001567 k z) : ∃ χ : (aeval y : MvPolynomial ι k →ₐ[k] Ω).toRingHom.range →+* L,
      ∀ P, χ ⟨aeval y P, P, rfl⟩ = aeval z P :=
  ⟨RingHom.liftOfSurjective _ (aeval y : MvPolynomial ι k →ₐ[k] Ω).toRingHom.rangeRestrict_surjective ⟨(aeval z : MvPolynomial ι k →ₐ[k] L).toRingHom,
    fun P hP => h (show aeval y P = 0 from congrArg Subtype.val hP)⟩, fun P => RingHom.liftOfRightInverse_comp_apply _ _ _ _ P⟩
theorem w020170 {σ : w816080} {Ω : Type} [Field Ω] [Algebra w687479 Ω] (e : σ.w300491 Ω) {a : Ω} (ha : a ∈ e.O) (h : e.val a ≠ 0) :
    a⁻¹ ∈ e.O ∧ e.val a⁻¹ = (e.val a)⁻¹ := by
  simpa [w057162] using (e.w519663 e.O.one_mem ha 0).2.2.2.2 (-1) ((e.w519663 ha ha 0).2.2.2.1.1 h)
theorem w224168 {σ : w816080} {Ω : Type} [Field Ω] [Algebra w687479 Ω] (e : σ.w300491 Ω) (B : Subring σ.Q) :
    ∃ B' : Subring Ω, ∀ a, a ∈ B' ↔ a ∈ e.O ∧ e.val a ∈ B :=
  ⟨(B.comap e.φ).map e.O.subtype, fun a => ⟨by rintro ⟨a, ha, rfl⟩; exact ⟨a.2, (e.v013988 a).symm ▸ ha⟩,
    fun h => ⟨⟨a, h.1⟩, show e.φ _ ∈ B from e.v013988 ⟨a, h.1⟩ ▸ h.2, rfl⟩⟩⟩
theorem w242512 {σ : w816080} {Ω : Type} [Field Ω] [Algebra w687479 Ω] (e : σ.w300491 Ω) (c : w687479) :
    ∀ᶠ i in σ.U, σ.rep (e.val (algebraMap w687479 Ω c)) i = c := by
  rw [(e.v013988 ⟨_, e.w700363 c⟩).trans (e.const c)]
  exact (σ.w081756 0 0 c 0).mono fun _ h => h.2.2.2.2.1

end
end w955610
