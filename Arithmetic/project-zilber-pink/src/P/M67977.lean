import Mathlib

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
set_option linter.style.haveILetI false
noncomputable section
namespace w581521.w704916
open LieAlgebra LieModule LieAlgebra.IsKilling LieSubalgebra Set

section
variable {L : Type} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L] [LieAlgebra.IsKilling ℂ L]
  {H : LieSubalgebra ℂ L} [H.IsCartanSubalgebra]

theorem w231646 (b : (rootSystem H).Base) (α : b.support) : (α : Weight ℂ H L).IsNonZero := by
  obtain ⟨⟨α, hα⟩, -⟩ := α
  simpa using hα

theorem w455520 (b : (rootSystem H).Base) (e f : b.support → L)
    (w976230 : ∀ α : b.support, e α ∈ rootSpace H α) (w339672 : ∀ α : b.support, f α ∈ rootSpace H (-↑α))
    (i j : b.support) (hij : i ≠ j) : ⁅e i, f j⁆ = 0 := by
  set χ : H → ℂ := ⇑i.val.val - ⇑j.val.val with hχ
  suffices rootSpace H χ = ⊥ by
    have aux : ⁅e i, f j⁆ ∈ rootSpace H χ := by
      rw [hχ, sub_eq_add_neg]
      exact mapsTo_toEnd_genWeightSpace_add_of_mem_rootSpace ℂ L H L _ _ (w976230 i) (w339672 j)
    simpa [this] using aux
  replace hij : χ ≠ 0 := by contrapose hij; rw [hχ, sub_eq_zero] at hij; aesop
  have := b.sub_notMem_range_root i.property j.property
  simp only [rootSystem_root_apply, mem_range, Subtype.exists, Finset.mem_filter,
    Finset.mem_univ, true_and, exists_prop, not_exists, not_and, ne_eq] at this
  contrapose! this
  exact ⟨⟨χ, this⟩, hij, LinearMap.ext fun x ↦ by simp [hχ]⟩

theorem w242804 (b : (rootSystem H).Base) (e : b.support → L)
    (w976230 : ∀ α : b.support, e α ∈ rootSpace H α) (i j : b.support) :
    ⁅(((rootSystem H).coroot j : H) : L), e i⁆ = b.cartanMatrix i j • e i := by
  have : (b.cartanMatrix i j : ℂ) = algebraMap ℤ ℂ (b.cartanMatrix i j) := by simp
  rw [← LieSubalgebra.coe_bracket_of_module, lie_eq_smul_of_mem_rootSpace (w976230 i),
    ← Int.cast_smul_eq_zsmul ℂ, this, RootPairing.Base.cartanMatrix, RootPairing.Base.cartanMatrixIn_def,
    RootPairing.algebraMap_pairingIn, rootSystem_coroot_apply, rootSystem_pairing_apply]
  rfl

theorem w793469 (b : (rootSystem H).Base) (f : b.support → L)
    (w339672 : ∀ α : b.support, f α ∈ rootSpace H (-↑α)) (i j : b.support) :
    ⁅(((rootSystem H).coroot j : H) : L), f i⁆ = -b.cartanMatrix i j • f i := by
  have : (b.cartanMatrix i j : ℂ) = algebraMap ℤ ℂ (b.cartanMatrix i j) := by simp
  rw [neg_smul, ← LieSubalgebra.coe_bracket_of_module, lie_eq_smul_of_mem_rootSpace (w339672 i),
    ← Int.cast_smul_eq_zsmul ℂ, this, RootPairing.Base.cartanMatrix, RootPairing.Base.cartanMatrixIn_def,
    RootPairing.algebraMap_pairingIn, rootSystem_coroot_apply, rootSystem_pairing_apply, Pi.neg_apply,
    neg_smul]
  rfl

theorem w646009 (b : (rootSystem H).Base) (i j : b.support) :
    ⁅(((rootSystem H).coroot i : H) : L), (((rootSystem H).coroot j : H) : L)⁆ = 0 := by
  simp [← LieSubalgebra.coe_bracket, trivial_lie_zero]

theorem w834091 (b : (rootSystem H).Base) :
    LinearIndependent ℂ (fun i : b.support => (((rootSystem H).coroot i : H) : L)) :=
  b.linearIndepOn_coroot.map_injOn H.incl.toLinearMap (by simp)

theorem w098024 (α β : Weight ℂ H L) (hα : α.IsNonZero) (hβ : β.IsNonZero)
    (w713276 : rootSpace H ((α : H → ℂ) + β) ≠ ⊥) {a x : L} (ha : a ∈ rootSpace H α) (ha0 : a ≠ 0)
    (hx : x ∈ rootSpace H β) (hx0 : x ≠ 0) : ⁅a, x⁆ ≠ 0 := by
  obtain ⟨a', ha', b', hb', hab⟩ := exists_mem_rootSpace_lie_ne_zero hα w713276
  obtain ⟨t, rfl⟩ : ∃ t : ℂ, t • a = a' :=
    Submodule.mem_span_singleton.mp (by rwa [← toSubmodule_rootSpace_eq_span α hα a ha0 ha])
  obtain ⟨s, rfl⟩ : ∃ s : ℂ, s • x = b' :=
    Submodule.mem_span_singleton.mp (by rwa [← toSubmodule_rootSpace_eq_span β hβ x hx0 hx])
  intro h0; apply hab; rw [smul_lie, lie_smul, h0, smul_zero, smul_zero]

abbrev w327268 (L : Type) [LieRing L] [LieAlgebra ℂ L] : RestrictScalars ℚ ℂ L ≃+ L :=
  RestrictScalars.addEquiv ℚ ℂ L

theorem w059148 (q : ℚ) (x : RestrictScalars ℚ ℂ L) :
    w327268 L (q • x) = (q : ℂ) • w327268 L x := by
  first
  | (rw [RestrictScalars.addEquiv_map_smul]; simp)
  | rfl
  | simp [RestrictScalars.smul_def]

set_option maxHeartbeats 1000000 in
theorem w998053 (b : (rootSystem H).Base) :
    ∃ V : LieSubalgebra ℚ (RestrictScalars ℚ ℂ L),
      (∀ x : L, (w327268 L).symm x ∈ V → x ∈ H →
        ∃ c : b.support → ℚ, x = ∑ i, (c i : ℂ) • (((rootSystem H).coroot i : H) : L)) ∧
      (∀ α : H.root, ∃ x : L, (w327268 L).symm x ∈ V ∧ x ∈ rootSpace H (α.1 : H → ℂ) ∧ x ≠ 0) := by
  have nz := w231646 b
  choose h e f ef_sl2 w976230 w339672 using fun α ↦ exists_isSl2Triple_of_weight_isNonZero (nz α)
  have w528185 (i : b.support) : h i = (rootSystem H).coroot i :=
    (ef_sl2 i).h_eq_coroot (nz i) (w976230 i) (w339672 i)
  simp_rw [w528185] at ef_sl2
  let S : Set (RestrictScalars ℚ ℂ L) :=
    range (fun i => (w327268 L).symm (e i)) ∪ range (fun i => (w327268 L).symm (f i))
  let V := lieSpan ℚ (RestrictScalars ℚ ℂ L) S
  have w951878 : ∀ i, (w327268 L).symm (e i) ∈ V := fun i => subset_lieSpan (mem_union_left _ ⟨i, rfl⟩)
  have w249025 : ∀ i, (w327268 L).symm (f i) ∈ V := fun i => subset_lieSpan (mem_union_right _ ⟨i, rfl⟩)
  have hV : ∀ i : b.support, (w327268 L).symm (((rootSystem H).coroot i : H) : L) ∈ V := by
    intro i
    have := V.lie_mem (w951878 i) (w249025 i)
    rw [← (ef_sl2 i).lie_e_f]
    exact this
  let hq : b.support → V := fun i => ⟨_, hV i⟩
  let eq' : b.support → V := fun i => ⟨_, w951878 i⟩
  let w733864 : b.support → V := fun i => ⟨_, w249025 i⟩
  have w477261 : lieSpan ℚ V (range eq' ∪ range w733864) = ⊤ := by
    have hpre : range eq' ∪ range w733864 = ((↑) : V → RestrictScalars ℚ ℂ L) ⁻¹' S := by
      ext x
      simp only [Set.mem_union, Set.mem_range, Set.mem_preimage, S]
      constructor
      · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩)
        · exact Or.inl ⟨i, rfl⟩
        · exact Or.inr ⟨i, rfl⟩
      · rintro (⟨i, hi⟩ | ⟨i, hi⟩)
        · exact Or.inl ⟨i, Subtype.ext hi⟩
        · exact Or.inr ⟨i, Subtype.ext hi⟩
    rw [hpre]; exact lieSpan_lieSpan_coe_preimage
  have w382661 : LinearIndependent ℚ (fun i : b.support => (w327268 L).symm (((rootSystem H).coroot i : H) : L)) := by
    refine Fintype.linearIndependent_iff.mpr ?_
    intro g hg i
    have h1 := congrArg (w327268 L) hg
    rw [map_sum, map_zero] at h1
    simp only [w059148, AddEquiv.apply_symm_apply] at h1
    have := Fintype.linearIndependent_iff.mp (w834091 b) (fun j => (g j : ℂ)) h1 i
    exact_mod_cast this
  have hli : LinearIndependent ℚ hq :=
    LinearIndependent.of_comp V.incl.toLinearMap w382661
  have w721173 : ∀ i, IsSl2Triple (hq i) (eq' i) (w733864 i) := fun i =>
    { h_ne_zero := fun h0 => (ef_sl2 i).h_ne_zero (by
        have := congrArg (fun x : V => w327268 L (x : RestrictScalars ℚ ℂ L)) h0
        exact this)
      lie_e_f := Subtype.ext (ef_sl2 i).lie_e_f
      lie_h_e_nsmul := Subtype.ext (ef_sl2 i).lie_h_e_nsmul
      lie_h_f_nsmul := Subtype.ext (ef_sl2 i).lie_h_f_nsmul }
  let w630828 : LieSubalgebra ℚ V := lieSpan ℚ V (range hq)
  let w413114 : LieAlgebra.Basis b.support w630828 :=
    { A := b.cartanMatrix
      h := hq
      e := eq'
      f := w733864
      cartan_eq_lieSpan := rfl
      span_ef := w477261
      linInd := hli
      nondegen := b.cartanMatrix_nondegenerate
      sl2 := w721173
      lie_h_h := fun i j => Subtype.ext (w646009 b i j)
      lie_h_e := fun i j => Subtype.ext (w242804 b e w976230 i j)
      lie_h_f := fun i j => Subtype.ext (w793469 b f w339672 i j)
      lie_e_f_ne := fun i j hij => Subtype.ext (w455520 b e f w976230 w339672 i j hij) }
  refine ⟨V, ?_, ?_⟩
  · intro x hxV hxH
    have w285364 : ∀ y : V, y ∈ w630828 → w327268 L (y : RestrictScalars ℚ ℂ L) ∈ H := by
      intro y hy
      induction hy using lieSpan_induction with
      | mem y hy => obtain ⟨i, rfl⟩ := hy; exact ((rootSystem H).coroot i).2
      | zero => exact H.zero_mem
      | add y z _ _ hy hz => exact H.add_mem hy hz
      | smul q y _ hy =>
        show w327268 L (q • (y : RestrictScalars ℚ ℂ L)) ∈ H
        rw [w059148]; exact H.smul_mem _ hy
      | lie y z _ _ hy hz => exact H.lie_mem hy hz
    letI := w413114.isLieAbelian_cartan
    have h0 : (⟨_, hxV⟩ : V) ∈ rootSpace w630828 (0 : w630828 → ℚ) := by
      rw [mem_genWeightSpace]
      intro y
      refine ⟨1, ?_⟩
      simp only [pow_one, Pi.zero_apply, zero_smul, sub_zero, LieModule.toEnd_apply_apply]
      apply Subtype.ext
      have hy := w285364 y.1 y.2
      have : ⁅(⟨_, hy⟩ : H), (⟨x, hxH⟩ : H)⁆ = 0 := trivial_lie_zero _ _ _ _
      have h5 := congrArg Subtype.val this
      exact h5
    have hc1 : w630828.toLieSubmodule = rootSpace w630828 0 := w413114.cartan_eq
    have w009678 : (w630828 : Submodule ℚ V) = Submodule.span ℚ (range hq) := w413114.coe_cartan_eq_span
    have h1 : (⟨_, hxV⟩ : V) ∈ w630828 := by rw [← hc1] at h0; exact h0
    have h2 : (⟨_, hxV⟩ : V) ∈ Submodule.span ℚ (range hq) := by rw [← w009678]; exact h1
    have w094650 : ∀ v ∈ Submodule.span ℚ (range hq), ∃ c : b.support → ℚ,
        w327268 L (v : RestrictScalars ℚ ℂ L) = ∑ i, (c i : ℂ) • (((rootSystem H).coroot i : H) : L) := by
      intro v w573381
      induction w573381 using Submodule.span_induction with
      | mem v w573381 =>
        obtain ⟨i, rfl⟩ := w573381
        classical
        refine ⟨Pi.single i 1, ?_⟩
        rw [Finset.sum_eq_single i]
        · simp only [Pi.single_eq_same, Rat.cast_one, one_smul]; rfl
        · intro j _ hj; simp [Pi.single_apply, hj]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      | zero => exact ⟨0, by show w327268 L 0 = _; simp⟩
      | add v w _ _ w573381 hw =>
        obtain ⟨c, hc⟩ := w573381
        obtain ⟨d, hd⟩ := hw
        refine ⟨c + d, ?_⟩
        show w327268 L ((v : RestrictScalars ℚ ℂ L) + (w : RestrictScalars ℚ ℂ L)) = _
        rw [map_add, hc, hd, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Pi.add_apply, Rat.cast_add, add_smul]
      | smul q v _ w573381 =>
        obtain ⟨c, hc⟩ := w573381
        refine ⟨q • c, ?_⟩
        show w327268 L (q • (v : RestrictScalars ℚ ℂ L)) = _
        rw [w059148, hc, Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Pi.smul_apply, smul_eq_mul, Rat.cast_mul, mul_smul]
    obtain ⟨c, hc⟩ := w094650 _ h2
    exact ⟨c, hc⟩
  · let pp : H.root → Prop := fun α =>
      (∃ x : L, (w327268 L).symm x ∈ V ∧ x ∈ rootSpace H (α.1 : H → ℂ) ∧ x ≠ 0) ∧
        (∃ x : L, (w327268 L).symm x ∈ V ∧ x ∈ rootSpace H (-(α.1 : H → ℂ)) ∧ x ≠ 0)
    have main : ∀ α : H.root, pp α := by
      intro α
      refine b.induction_add (p := pp) α ?_ ?_ ?_
      · intro i hi
        simp only [pp] at hi ⊢
        obtain ⟨⟨x, hx1, hx2, hx3⟩, ⟨y, hy1, hy2, w722886⟩⟩ := hi
        have hneg : (((rootSystem H).reflectionPerm i i).1 : H → ℂ) = -((i.1 : Weight ℂ H L) : H → ℂ) := by
          have h1 : (rootSystem H).root ((rootSystem H).reflectionPerm i i) = -(rootSystem H).root i := by
            rw [RootPairing.root_reflectionPerm, RootPairing.reflection_apply_self]
          funext u
          exact congrArg (fun φ : Module.Dual ℂ H => φ u) h1
        rw [hneg, neg_neg]
        exact ⟨⟨y, hy1, hy2, w722886⟩, ⟨x, hx1, hx2, hx3⟩⟩
      · intro i hi
        let i' : b.support := ⟨i, hi⟩
        have a1 : e i' ∈ rootSpace H ((i.1 : Weight ℂ H L) : H → ℂ) := w976230 i'
        have a2 : f i' ∈ rootSpace H (-((i.1 : Weight ℂ H L) : H → ℂ)) := w339672 i'
        exact ⟨⟨e i', w951878 i', a1, (ef_sl2 i').e_ne_zero⟩, ⟨f i', w249025 i', a2, (ef_sl2 i').f_ne_zero⟩⟩
      · intro i j k hk hi hj
        simp only [pp] at hi ⊢
        obtain ⟨⟨x, hxV, hx, hx0⟩, ⟨y, hyV, hy, hy0⟩⟩ := hi
        let j' : b.support := ⟨j, hj⟩
        have w147691 : (i.1 : Weight ℂ H L).IsNonZero := H.isNonZero_coe_root i
        have w107886 : (j.1 : Weight ℂ H L).IsNonZero := H.isNonZero_coe_root j
        have hk' : (k.1 : H → ℂ) = (j.1 : H → ℂ) + (i.1 : H → ℂ) := by
          funext u
          have := DFunLike.congr_fun hk u
          simp only [LinearMap.add_apply] at this
          show (k.1 : H → ℂ) u = (j.1 : H → ℂ) u + (i.1 : H → ℂ) u
          rw [add_comm]; exact this
        have w713276 : rootSpace H ((j.1 : H → ℂ) + (i.1 : H → ℂ)) ≠ ⊥ := by
          rw [← hk']; exact k.1.genWeightSpace_ne_bot
        have w333658 := w098024 j.1 i.1 w107886 w147691 w713276 (w976230 j') (ef_sl2 j').e_ne_zero hx hx0
        have hmem : ⁅e j', x⁆ ∈ rootSpace H (k.1 : H → ℂ) := by
          rw [hk']; exact mapsTo_toEnd_genWeightSpace_add_of_mem_rootSpace ℂ L H L _ _ (w976230 j') hx
        have hsum : ((-j.1 : Weight ℂ H L) : H → ℂ) + ((-i.1 : Weight ℂ H L) : H → ℂ) =
            ((-k.1 : Weight ℂ H L) : H → ℂ) := by
          rw [Weight.coe_neg, Weight.coe_neg, Weight.coe_neg, hk', neg_add]
        have hne' : rootSpace H (((-j.1 : Weight ℂ H L) : H → ℂ) + ((-i.1 : Weight ℂ H L) : H → ℂ)) ≠ ⊥ := by
          rw [hsum]; exact (-k.1).genWeightSpace_ne_bot
        have w353545 := w098024 (-j.1) (-i.1) w107886.neg w147691.neg hne'
          (by rw [Weight.coe_neg]; exact w339672 j') (ef_sl2 j').f_ne_zero
          (by rw [Weight.coe_neg]; exact hy) hy0
        have w455385 : ⁅f j', y⁆ ∈ rootSpace H (-(k.1 : H → ℂ)) := by
          have := mapsTo_toEnd_genWeightSpace_add_of_mem_rootSpace ℂ L H L _ _ (w339672 j') hy
          rw [hk', neg_add]; exact this
        exact ⟨⟨_, V.lie_mem (w951878 j') hxV, hmem, w333658⟩, ⟨_, V.lie_mem (w249025 j') hyV, w455385, w353545⟩⟩
    exact fun α => (main α).1


theorem w706462 (b : (rootSystem H).Base) (u v : L) (t : ℂ)
    (hu : ∃ c : b.support → ℚ, u = ∑ i, (c i : ℂ) • (((rootSystem H).coroot i : H) : L))
    (w573381 : ∃ c : b.support → ℚ, v = ∑ i, (c i : ℂ) • (((rootSystem H).coroot i : H) : L))
    (hu0 : u ≠ 0) (htv : v = t • u) : ∃ q : ℚ, t = q := by
  obtain ⟨w144888, hcu⟩ := hu
  obtain ⟨w321856, w144612⟩ := w573381
  have hsum : ∑ i, ((w321856 i : ℂ) - t * w144888 i) • (((rootSystem H).coroot i : H) : L) = 0 := by
    simp only [sub_smul, Finset.sum_sub_distrib, mul_smul, ← Finset.smul_sum, ← hcu, ← w144612]
    rw [htv, sub_self]
  have w745081 := Fintype.linearIndependent_iff.mp (w834091 b) _ hsum
  obtain ⟨i, hi⟩ : ∃ i, w144888 i ≠ 0 := by
    by_contra w713276
    simp only [ne_eq, not_exists, not_not] at w713276
    apply hu0
    rw [hcu]; simp [w713276]
  have hci : (w144888 i : ℂ) ≠ 0 := by exact_mod_cast hi
  refine ⟨w321856 i / w144888 i, ?_⟩
  rw [Rat.cast_div, eq_div_iff hci]
  linear_combination -(w745081 i)

end

section
variable {L : Type} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L] [LieAlgebra.IsKilling ℂ L]

theorem w720940 (H : LieSubalgebra ℂ L) [H.IsCartanSubalgebra] :
    ∃ e : ↥(LieSubalgebra.root (H := H)) → L,
    (∀ α, e α ∈ rootSpace H (α.1 : H → ℂ) ∧ e α ≠ 0) ∧
    (∀ α β γ : ↥(LieSubalgebra.root (H := H)), (γ.1 : H → ℂ) = α.1 + β.1 →
      ∃ q : ℚ, ⁅e α, e β⁆ = (q : ℂ) • e γ) ∧
    ∀ α β : ↥(LieSubalgebra.root (H := H)), (β.1 : H → ℂ) = -(α.1 : H → ℂ) →
      ∃ q : ℚ, ⁅e α, e β⁆ = (q : ℂ) • ((coroot α.1 : H) : L) := by
  obtain ⟨b⟩ := (rootSystem H).nonempty_base
  obtain ⟨V, hH, hR⟩ := w998053 b
  choose e w654133 he heN using hR
  have hnz : ∀ α : H.root, (α.1 : Weight ℂ H L).IsNonZero := fun α => H.isNonZero_coe_root α
  have w784771 : ∀ α : H.root, ((coroot α.1 : H) : L) ≠ 0 := by
    intro α h0
    have : coroot α.1 = 0 := Subtype.ext h0
    exact hnz α (coroot_eq_zero_iff.mp this)
  have w732764 : ∀ (x y : L) (γ : H → ℂ), x ∈ rootSpace H γ → y ∈ rootSpace H (-γ) → ⁅x, y⁆ ∈ H := by
    intro x y γ hx hy
    have h1 := lie_mem_genWeightSpace_of_mem_genWeightSpace hx hy
    have h2 : ⁅x, y⁆ ∈ rootSpace H (0 : H → ℂ) := by rw [← add_neg_cancel γ]; exact h1
    rw [rootSpace_zero_eq] at h2
    exact h2
  have w183632 : ∀ α : H.root, rootSpace H (0 : H → ℂ) ≠ ⊥ := by
    intro α h0
    have h1 : ((coroot α.1 : H) : L) ∈ rootSpace H (0 : H → ℂ) := by
      rw [rootSpace_zero_eq]; exact (coroot α.1).2
    rw [h0] at h1
    exact w784771 α ((LieSubmodule.mem_bot _).mp h1)
  have hneg : ∀ α : H.root, ∃ δ : H.root, (δ.1 : H → ℂ) = -(α.1 : H → ℂ) := fun α =>
    ⟨⟨-α.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hnz α).neg⟩⟩, Weight.coe_neg⟩
  refine ⟨e, fun α => ⟨he α, heN α⟩, ?_, ?_⟩
  · intro α β γ hγ
    have hmem : ⁅e α, e β⁆ ∈ rootSpace H (γ.1 : H → ℂ) := by
      rw [hγ]; exact lie_mem_genWeightSpace_of_mem_genWeightSpace (he α) (he β)
    have w217862 := toSubmodule_rootSpace_eq_span γ.1 (hnz γ) (e γ) (heN γ) (he γ)
    obtain ⟨t, ht⟩ : ∃ t : ℂ, t • e γ = ⁅e α, e β⁆ :=
      Submodule.mem_span_singleton.mp (by rw [← w217862]; exact hmem)
    obtain ⟨δ, hδ⟩ := hneg γ
    have w728815 : e δ ∈ rootSpace H (-(γ.1 : H → ℂ)) := by rw [← hδ]; exact he δ
    have w713276 : rootSpace H ((γ.1 : H → ℂ) + (δ.1 : H → ℂ)) ≠ ⊥ := by
      rw [hδ, add_neg_cancel]; exact w183632 γ
    have hu0 : ⁅e γ, e δ⁆ ≠ 0 :=
      w098024 γ.1 δ.1 (hnz γ) (hnz δ) w713276 (he γ) (heN γ) (he δ) (heN δ)
    have huH : ⁅e γ, e δ⁆ ∈ H := w732764 _ _ _ (he γ) w728815
    have w013285 : ⁅⁅e α, e β⁆, e δ⁆ ∈ H := w732764 _ _ _ hmem w728815
    have huV : (w327268 L).symm ⁅e γ, e δ⁆ ∈ V := V.lie_mem (w654133 γ) (w654133 δ)
    have w012497 : (w327268 L).symm ⁅⁅e α, e β⁆, e δ⁆ ∈ V :=
      V.lie_mem (V.lie_mem (w654133 α) (w654133 β)) (w654133 δ)
    obtain ⟨q, hq⟩ := w706462 b _ _ t (hH _ huV huH) (hH _ w012497 w013285) hu0 (by rw [← ht, smul_lie])
    exact ⟨q, by rw [← ht, hq]⟩
  · intro α β hβ
    have w116073 : e β ∈ rootSpace H (-(α.1 : H → ℂ)) := by rw [← hβ]; exact he β
    have hw : ⁅e α, e β⁆ ∈ H := w732764 _ _ _ (he α) w116073
    have hcs : (⟨_, hw⟩ : H) ∈ corootSpace (α.1 : H → ℂ) :=
      (mem_corootSpace _).mpr (Submodule.subset_span ⟨e α, he α, e β, w116073, rfl⟩)
    have hcs' : (⟨_, hw⟩ : H) ∈ (ℂ ∙ coroot α.1) := by
      rw [← coe_corootSpace_eq_span_singleton]; exact hcs
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp hcs'
    have ht' : ⁅e α, e β⁆ = t • ((coroot α.1 : H) : L) := by
      have := congrArg Subtype.val ht
      exact this.symm
    have w012497 : (w327268 L).symm ⁅e α, e β⁆ ∈ V := V.lie_mem (w654133 α) (w654133 β)
    have w348851 : ∃ c : b.support → ℚ,
        ((coroot α.1 : H) : L) = ∑ i, (c i : ℂ) • (((rootSystem H).coroot i : H) : L) := by
      obtain ⟨c, hc⟩ : ∃ c : b.support → ℤ, ∑ i, (c i : ℂ) • (((rootSystem H).coroot i : H) : L) =
          ((coroot α.1 : H) : L) := by
        have h1 := b.coroot_mem_span_int α
        rw [Set.image_eq_range, Submodule.mem_span_range_iff_exists_fun] at h1
        obtain ⟨c, hc⟩ := h1
        refine ⟨c, ?_⟩
        rw [← rootSystem_coroot_apply, ← hc]
        simp [Int.cast_smul_eq_zsmul]
      exact ⟨fun i => (c i : ℚ), by rw [← hc]; simp⟩
    obtain ⟨q, hq⟩ := w706462 b _ _ t w348851 (hH _ w012497 hw) (w784771 α) ht'
    exact ⟨q, by rw [ht', hq]⟩

end

end w581521.w704916
