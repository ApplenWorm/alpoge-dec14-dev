import P.M35447

noncomputable section

namespace w439130.w902588.w647378.w828494

open IntermediateField

theorem w718807 {Ω V : Type} [Field Ω] [AddCommGroup V] [Module Ω V]
    [FiniteDimensional Ω V] {r : ℕ} (hV : Module.finrank Ω V = r + 1) (v₀ : V) (hv₀ : v₀ ≠ 0)
    (S : Set V) (hS : ⊤ ≤ Submodule.span Ω (insert v₀ S)) :
    ∃ e : Fin r → V, (∀ i, e i ∈ S) ∧
      ∀ (c₀ : Ω) (c : Fin r → Ω), c₀ • v₀ + ∑ i, c i • e i = 0 → c₀ = 0 ∧ c = 0 := by
  classical
  obtain ⟨b, hbt, w718680, w477261, hli⟩ := exists_linearIndepOn_extension (v := id)
    (s := {v₀}) (t := insert v₀ S) ((linearIndepOn_singleton_iff Ω).2 hv₀)
    (Set.singleton_subset_iff.2 (Set.mem_insert _ _))
  simp only [Set.image_id] at w477261
  have w382661 : LinearIndependent Ω ((↑) : b → V) := hli
  have htop : ⊤ ≤ Submodule.span Ω (Set.range ((↑) : b → V)) := by
    rw [Subtype.range_coe]
    exact hS.trans (Submodule.span_le.2 w477261)
  let bas := Module.Basis.mk w382661 htop
  have : Finite b := Module.Finite.finite_basis bas
  have : Fintype b := Fintype.ofFinite b
  have hcb : Fintype.card b = r + 1 := by
    rw [← hV, Module.finrank_eq_card_basis bas]
  let a : b := ⟨v₀, w718680 rfl⟩
  have hca : Fintype.card {x : b // x ≠ a} = r := by
    have h := Fintype.card_congr (Equiv.optionSubtypeNe a)
    rw [Fintype.card_option, hcb] at h
    omega
  let e' : Fin r ≃ {x : b // x ≠ a} := (Fintype.equivFinOfCardEq hca).symm
  refine ⟨fun i => ((e' i : b) : V), fun i => ?_, fun c₀ c h => ?_⟩
  · rcases hbt (e' i : b).2 with h | h
    · exact absurd (Subtype.ext h) (e' i).2
    · exact h
  · have hf : LinearIndependent Ω
        (fun o : Option (Fin r) => ((Equiv.optionSubtypeNe a (o.map e') : b) : V)) :=
      w382661.comp _ ((Equiv.optionSubtypeNe a).injective.comp (Option.map_injective e'.injective))
    have h0 := Fintype.linearIndependent_iff.1 hf (fun o => o.elim c₀ c)
      (by simpa [Fintype.sum_option, a] using h)
    exact ⟨h0 none, funext fun i => h0 (some i)⟩

variable {L Ω : Type} [Field L] [Field Ω] [Algebra ℂ L] [Algebra L Ω] [Algebra ℂ Ω]
  [IsScalarTower ℂ L Ω] {t : Ω}

omit [Algebra ℂ L] [Algebra ℂ Ω] [IsScalarTower ℂ L Ω] in
theorem w189790 {ι : Type} (s : Finset ι) (f : ι → Derivation ℤ Ω Ω) (z : Ω) :
    (∑ i ∈ s, f i) z = ∑ i ∈ s, f i z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Derivation.add_apply, ih]

omit [Algebra ℂ L] [Algebra ℂ Ω] [IsScalarTower ℂ L Ω] in
theorem w804622 (hb : v696127 L t) : IsTranscendenceBasis L (fun _ : Unit => t) := by
  have hai : AlgebraicIndependent L (fun _ : Unit => t) :=
    algebraicIndependent_unique_type_iff.2 hb.trans
  refine hai.isTranscendenceBasis_iff_isAlgebraic.2 ?_
  rw [Set.range_const]
  exact (IntermediateField.isAlgebraic_adjoin_iff_top (F := L) (s := {t}) (S := Ω)).1 hb.alg

omit [Algebra ℂ L] [Algebra ℂ Ω] [IsScalarTower ℂ L Ω] in
theorem w967940 (hD : w723644) (hb : v696127 L t) {D D' : Derivation ℤ Ω Ω}
    (h : ∀ c, D (algebraMap L Ω c) = 0) (h' : ∀ c, D' (algebraMap L Ω c) = 0) (ht : D t = D' t) :
    D = D' := by
  have := hb.char
  exact ((hD L Ω).1 Unit _ (w804622 hb) 0 (fun _ => D t)).unique
    ⟨fun c => by simpa using h c, fun _ => rfl⟩ ⟨fun c => by simpa using h' c, fun _ => ht.symm⟩

omit [Algebra ℂ L] [Algebra ℂ Ω] [IsScalarTower ℂ L Ω] in
theorem w599980 (hD : w723644) (hb : v696127 L t) (δ : Derivation ℤ L L) :
    ∃ D : Derivation ℤ Ω Ω, D t = 0 ∧ ∀ c, D (algebraMap L Ω c) = algebraMap L Ω (δ c) := by
  have := hb.char
  obtain ⟨D, ⟨h1, h2⟩, -⟩ := (hD L Ω).1 Unit _ (w804622 hb)
    ((Algebra.linearMap L Ω).compDer δ) (fun _ => 0)
  exact ⟨D, h2 (), fun c => h1 c⟩

omit [Algebra ℂ L] [Algebra ℂ Ω] [IsScalarTower ℂ L Ω] in
theorem w950542 (hD : w723644) (hb : v696127 L t) {d₀ : Derivation ℤ Ω Ω}
    (h1 : d₀ t = 1) (h0 : ∀ c, d₀ (algebraMap L Ω c) = 0) {x : Ω} (hx : Transcendental L x) :
    d₀ x ≠ 0 := by
  have := hb.char
  intro hx0
  apply hx
  rw [(hD L Ω).2 x]
  intro D hD'
  have hD0 : D = D t • d₀ :=
    w967940 hD hb hD' (fun c => by simp [h0]) (by simp [h1])
  rw [hD0]
  simp [hx0]

variable (L t) in
def w252874 (Y : Set Ω) : Set (Y → Ω) :=
  {v | ∃ D : Derivation ℤ Ω Ω, w900565 D ∧ D t = 0 ∧ (∀ c, ∃ c', D (algebraMap L Ω c) = algebraMap L Ω c') ∧
    v = fun y : Y => D y}

theorem w374575 (hD : w723644) (hb : v696127 L t) {d₀ : Derivation ℤ Ω Ω}
    (h1 : d₀ t = 1) (h0 : ∀ c, d₀ (algebraMap L Ω c) = 0) (Y : Set Ω) (w179044 : Y.Finite)
    (hY : AlgebraicIndepOn ℂ id Y) :
    ⊤ ≤ Submodule.span Ω (insert (fun y : Y => d₀ y) (w252874 L t Y)) := by
  classical
  have := hb.char
  have : Finite Y := w179044
  have w524057 : FaithfulSMul ℂ L :=
    (faithfulSMul_iff_algebraMap_injective ℂ L).2 (algebraMap ℂ L).injective
  have w161774 : FaithfulSMul ℂ Ω :=
    (faithfulSMul_iff_algebraMap_injective ℂ Ω).2 (algebraMap ℂ Ω).injective
  obtain ⟨B, hB⟩ := exists_isTranscendenceBasis ℂ L
  have hT := hB.sumElim_comp (w804622 hb)
  set T : Unit ⊕ B → Ω := Sum.elim (fun _ : Unit => t) (algebraMap L Ω ∘ ((↑) : B → L)) with w954161
  have w534853 : (AlgebraicIndependent.matroid ℂ Ω).IsBase (Set.range T) :=
    AlgebraicIndependent.matroid_isBase_iff.2 hT.to_subtype_range
  have w050912 : (AlgebraicIndependent.matroid ℂ Ω).Indep Y :=
    AlgebraicIndependent.matroid_indep_iff.2 hY
  have w217862 : (AlgebraicIndependent.matroid ℂ Ω).Spanning (Y ∪ Set.range T) :=
    w534853.spanning.superset Set.subset_union_right (by simp)
  obtain ⟨U, hU, w012778, w455757⟩ := w050912.exists_isBase_subset_spanning w217862 Set.subset_union_left
  have w623420 : IsTranscendenceBasis ℂ ((↑) : U → Ω) := AlgebraicIndependent.matroid_isBase_iff.1 hU
  have hfin : (Set.range T \ U).Finite := by
    rw [← Set.encard_lt_top_iff, w534853.encard_sdiff_comm hU]
    refine lt_of_le_of_lt (Set.encard_le_encard fun z hz => ?_) w179044.encard_lt_top
    rcases w455757 hz.1 with h | h
    · exact h
    · exact absurd h hz.2
  have hinj : Function.Injective fun b : B => algebraMap L Ω b :=
    (algebraMap L Ω).injective.comp Subtype.val_injective
  have hGf : ((fun b : B => algebraMap L Ω b) ⁻¹' ((Set.range T \ U) ∪ Y)).Finite :=
    (hfin.union w179044).preimage hinj.injOn
  set G := hGf.toFinset with hG
  have hδ : ∀ b : B, ∃ δ : Derivation ℤ L L, (∀ c : ℂ, δ (algebraMap ℂ L c) = 0) ∧
      ∀ b' : B, δ b' = if b' = b then 1 else 0 := fun b => by
    obtain ⟨δ, ⟨h1, h2⟩, -⟩ := (hD ℂ L).1 B _ hB 0 (fun b' => if b' = b then 1 else 0)
    exact ⟨δ, fun c => by simpa using h1 c, h2⟩
  choose δ w522544 hδ1 using hδ
  choose w387423 w378312 hDL using fun b => w599980 hD hb (δ b)
  have w218294 : ∀ b (c : ℂ), w387423 b (algebraMap ℂ Ω c) = 0 := fun b c => by
    rw [IsScalarTower.algebraMap_apply ℂ L Ω, hDL, w522544, map_zero]
  have hmem : ∀ b, (fun y : Y => w387423 b y) ∈ w252874 L t Y :=
    fun b => ⟨w387423 b, w218294 b, w378312 b, fun c => ⟨δ b c, hDL b c⟩, rfl⟩
  have w251510 : ∀ c : ℂ, d₀ (algebraMap ℂ Ω c) = 0 := fun c => by
    rw [IsScalarTower.algebraMap_apply ℂ L Ω, h0]
  rw [← (Pi.basisFun Ω Y).span_eq]
  refine Submodule.span_le.2 ?_
  rintro _ ⟨w253539, rfl⟩
  obtain ⟨E, ⟨w076856, w400209⟩, -⟩ :=
    (hD ℂ Ω).1 U _ w623420 0 (fun z => if (z : Ω) = w253539 then 1 else 0)
  have hrep : E = E t • d₀ + ∑ b ∈ G, E (algebraMap L Ω b) • w387423 b := by
    refine ((hD ℂ Ω).1 _ T hT 0 (fun i => E (T i))).unique ⟨w076856, fun _ => rfl⟩ ⟨fun c => ?_, ?_⟩
    · simp [w251510, w218294]
    · rintro (u | b')
      · simp [T, h1, w378312]
      · simp only [T, Sum.elim_inr, Function.comp_apply, Derivation.add_apply,
          Derivation.smul_apply, w189790, h0, hDL, hδ1, smul_eq_mul, mul_zero, zero_add]
        simp only [apply_ite (algebraMap L Ω), map_one, map_zero, mul_ite, mul_one, mul_zero,
          Finset.sum_ite_eq, hG, Set.Finite.mem_toFinset]
        split_ifs with hb'
        · rfl
        · have w789912 : algebraMap L Ω b' ∈ Set.range T := ⟨Sum.inr b', rfl⟩
          have w105713 : algebraMap L Ω b' ∈ U := by
            by_contra hn
            exact hb' (Or.inl ⟨w789912, hn⟩)
          have w098717 : algebraMap L Ω b' ∉ Y := fun hn => hb' (Or.inr hn)
          have := w400209 ⟨_, w105713⟩
          simp only at this
          rw [this]
          split_ifs with h
          · exact absurd (h ▸ w253539.2) w098717
          · rfl
  have w908846 : Pi.basisFun Ω Y w253539 = E t • (fun y : Y => d₀ y) +
      ∑ b ∈ G, E (algebraMap L Ω b) • (fun y : Y => w387423 b y) := by
    funext y
    have hy := congrArg (fun D : Derivation ℤ Ω Ω => D (y : Ω)) hrep
    simp only [Derivation.add_apply, Derivation.smul_apply, w189790] at hy
    rw [w400209 ⟨y, w012778 y.2⟩] at hy
    simp only [Pi.basisFun_apply, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, Pi.single_apply,
      smul_eq_mul] at hy ⊢
    rw [← hy]
    simp only [Subtype.ext_iff]
  rw [w908846]
  exact add_mem (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
    (Submodule.sum_mem _ fun b _ => Submodule.smul_mem _ _
      (Submodule.subset_span (Set.mem_insert_of_mem _ (hmem b))))

end w439130.w902588.w647378.w828494

namespace w439130.w902588.w647378

open w828494

theorem w111998 : w135151 := by
  unfold w135151 w868698
  rintro hD L Ω _ _ _ _ _ _ t hb K r hK ⟨x, hxK, w254762⟩
  classical
  have := hb.char
  obtain ⟨d₀, ⟨h0, h1⟩, -⟩ := (hD L Ω).1 Unit _ (w804622 hb) 0 (fun _ => 1)
  replace h0 : ∀ c, d₀ (algebraMap L Ω c) = 0 := fun c => by simpa using h0 c
  replace h1 : d₀ t = 1 := h1 ()
  let w374815 : K := ⟨x, hxK⟩
  have w721282 : Transcendental ℂ w374815 := fun h =>
    w254762 ((h.algHom K.val).extendScalars (algebraMap ℂ L).injective)
  obtain ⟨u, hxu, hu⟩ := exists_isTranscendenceBasis_superset (R := ℂ) (A := K) (s := {w374815})
    (by rw [AlgebraicIndepOn, algebraicIndependent_unique_type_iff]; exact w721282)
  have hcard : Cardinal.mk u = (r + 1 : ℕ) := hu.cardinalMk_eq_trdeg.trans hK
  have w764059 : u.Finite := Cardinal.mk_lt_aleph0_iff.1 (by rw [hcard]; exact Cardinal.natCast_lt_aleph0)
  have : Fintype u := w764059.fintype
  have hcu : Fintype.card u = r + 1 := by
    have := Cardinal.mk_fintype u
    exact_mod_cast this.symm.trans hcard
  set Y : Set Ω := (Subtype.val : K → Ω) '' u with w850221
  have hY : AlgebraicIndepOn ℂ id Y :=
    (hu.1.map' (f := K.val) Subtype.val_injective).image
  have w179044 : Y.Finite := w764059.image _
  have : Fintype Y := w179044.fintype
  have hV : Module.finrank Ω (Y → Ω) = r + 1 := by
    rw [Module.finrank_fintype_fun_eq_card,
      ← Fintype.card_congr (Equiv.Set.image _ u Subtype.val_injective), hcu]
  have w364623 : x ∈ Y := ⟨w374815, hxu rfl, rfl⟩
  have w221876 : (fun y : Y => d₀ y) ≠ 0 := fun h =>
    w950542 hD hb h1 h0 w254762 (congrFun h ⟨x, w364623⟩)
  obtain ⟨e, he, hind⟩ := w718807 hV _ w221876 (w252874 L t Y) (w374575 hD hb h1 h0 Y w179044 hY)
  simp only [w252874, Set.mem_ofPred_eq] at he
  choose D w703246 w378312 hDL w739702 using he
  refine ⟨d₀, D, ⟨h1, h0⟩, fun i => ⟨w703246 i, w378312 i, hDL i⟩, fun c₀ c hc => hind c₀ c ?_⟩
  funext y
  obtain ⟨w, -, hw⟩ := y.2
  have := hc y (hw ▸ w.2)
  simp only [Pi.add_apply, Pi.smul_apply, Finset.sum_apply, w739702, smul_eq_mul, Pi.zero_apply]
  exact this

end w439130.w902588.w647378
