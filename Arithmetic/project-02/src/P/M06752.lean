import P.M42263

noncomputable section

namespace w439130.w285463



namespace w383983

open Polynomial IntermediateField

def w630204 {F : Type} [Field F] (σ : F →+* ℂ) : Set ℂ :=
  {z | ∀ p : F[X], p.eval₂ σ z = 0 → p = 0}

theorem w228984 {F : Type} [Field F] [NumberField F] (σ : F →+* ℂ) :
    MeasurableSet (w630204 σ) := by
  have : Countable F := Finsupp.Countable.of_moduleFinite (R := ℚ)
  have : Countable F[X] := Polynomial.toFinsupp_injective.countable
  have h : (w630204 σ)ᶜ = ⋃ p : {p : F[X] // p ≠ 0}, {z | (p.1.map σ).IsRoot z} := by
    ext z
    simp only [w630204, Set.mem_compl_iff, Set.mem_ofPred_eq, not_forall, Set.mem_iUnion,
      IsRoot.def, eval_map]
    constructor
    · rintro ⟨p, hp, w713276⟩
      exact ⟨⟨p, w713276⟩, hp⟩
    · rintro ⟨⟨p, w713276⟩, hp⟩
      exact ⟨p, hp, w713276⟩
  rw [← compl_compl (w630204 σ), h]
  refine MeasurableSet.compl (Set.Countable.measurableSet ?_)
  refine Set.countable_iUnion fun p => (Polynomial.finite_setOfPred_isRoot ?_).countable
  exact (Polynomial.map_ne_zero_iff σ.injective).2 p.2

theorem w637956 {F K : Type} [Field F] [Field K] [Algebra F K] {σ : F →+* ℂ}
    (χ : v106995 K σ) {t : K} (ht : Transcendental F t) : χ.1 t ∈ w630204 σ := by
  intro p hp
  by_contra w713276
  apply ht
  refine ⟨p, w713276, ?_⟩
  have h : χ.1 (aeval t p) = p.eval₂ σ (χ.1 t) := by
    rw [aeval_def, hom_eval₂, χ.2]
  rw [hp] at h
  exact (injective_iff_map_eq_zero χ.1).1 χ.1.injective _ h

theorem w948445 {F K : Type} [Field F] [Field K] [Algebra F K] {σ : F →+* ℂ} {t y : K}
    (w722735 : IntermediateField.adjoin F {t, y} = ⊤) {χ χ' : v106995 K σ}
    (ht : χ.1 t = χ'.1 t) (hy : χ.1 y = χ'.1 y) : χ = χ' := by
  let S : IntermediateField F K := (RingHom.eqLocusField χ.1 χ'.1).toIntermediateField
    fun x => by
      show χ.1 (algebraMap F K x) = χ'.1 (algebraMap F K x)
      rw [← RingHom.comp_apply, χ.2, ← RingHom.comp_apply, χ'.2]
  have hS : IntermediateField.adjoin F {t, y} ≤ S := by
    rw [IntermediateField.adjoin_le_iff]
    rintro x (rfl | rfl)
    · exact ht
    · exact hy
  apply Subtype.ext
  ext x
  have hx : x ∈ S := hS (w722735 ▸ IntermediateField.mem_top)
  exact hx

theorem w667821 (hB : v782116) {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]
    (hK : w199692 F K) (σ : F →+* ℂ) {t y u s d w738747 w398810 : K} (ht : Transcendental F t)
    (w722735 : IntermediateField.adjoin F {t, y} = ⊤) (hd : d ≠ 0)
    (hu : KaehlerDifferential.D F K u = d • KaehlerDifferential.D F K t)
    (hy : KaehlerDifferential.D F K y = w738747 • KaehlerDifferential.D F K t)
    (hs : KaehlerDifferential.D F K s = w398810 • KaehlerDifferential.D F K t)
    (χ₀ : v106995 K σ) :
    ∃ (U V : Set ℂ) (w971534 w338389 fs : ℂ → ℂ), IsOpen U ∧ IsOpen V ∧ χ₀.1 t ∈ U ∧ χ₀.1 y ∈ V ∧
      ContinuousOn w971534 U ∧ DifferentiableOn ℂ w338389 U ∧ ContinuousOn fs U ∧ Set.InjOn w338389 U ∧
      (∀ χ : v106995 K σ, χ.1 t ∈ U → χ.1 y ∈ V → χ.1 y = w971534 (χ.1 t) ∧
        χ.1 u = w338389 (χ.1 t) ∧ χ.1 d = deriv w338389 (χ.1 t) ∧ χ.1 s = fs (χ.1 t)) ∧
      ∀ z ∈ U, z ∈ w630204 σ → ∃ χ : v106995 K σ, χ.1 t = z ∧ χ.1 y ∈ V := by
  obtain ⟨w383021, w844658, f1, w721042, hV1, w038255, hy1, hf1, h1, e1⟩ := hB F K hK σ t y y w738747 χ₀ ht w722735 hy
  obtain ⟨w851666, w486047, f2, w315701, hV2, w342257, hy2, hf2, h2, -⟩ := hB F K hK σ t y u d χ₀ ht w722735 hu
  obtain ⟨w732818, w108747, w207706, w015004, hV3, w000344, w722886, w698407, h3, -⟩ := hB F K hK σ t y s w398810 χ₀ ht w722735 hs
  have w579870 : deriv f2 (χ₀.1 t) ≠ 0 := by
    rw [← (h2 χ₀ w342257 hy2).2]
    exact (map_ne_zero_iff _ χ₀.1.injective).2 hd
  have hstrict := (hf2.analyticAt (w315701.mem_nhds w342257)).hasStrictDerivAt
  obtain ⟨W, w598214, w909655, w448513⟩ := mem_nhds_iff.1 (hstrict.eventually_left_inverse w579870)
  have hV : IsOpen (w844658 ∩ w486047 ∩ w108747) := (hV1.inter hV2).inter hV3
  have hUo : IsOpen (w383021 ∩ f1 ⁻¹' (w844658 ∩ w486047 ∩ w108747) ∩ w851666 ∩ w732818 ∩ W) :=
    (((hf1.continuousOn.isOpen_inter_preimage w721042 hV).inter w315701).inter w015004).inter w909655
  have w600756 : f1 (χ₀.1 t) = χ₀.1 y := (h1 χ₀ w038255 hy1).1.symm
  refine ⟨w383021 ∩ f1 ⁻¹' (w844658 ∩ w486047 ∩ w108747) ∩ w851666 ∩ w732818 ∩ W, w844658 ∩ w486047 ∩ w108747, f1, f2, w207706, hUo, hV,
    ⟨⟨⟨⟨w038255, ?_⟩, w342257⟩, w000344⟩, w448513⟩, ⟨⟨hy1, hy2⟩, w722886⟩,
    hf1.continuousOn.mono fun z hz => hz.1.1.1.1, hf2.mono fun z hz => hz.1.1.2,
    w698407.continuousOn.mono fun z hz => hz.1.2, ?_, ?_, ?_⟩
  · show f1 (χ₀.1 t) ∈ w844658 ∩ w486047 ∩ w108747
    rw [w600756]
    exact ⟨⟨hy1, hy2⟩, w722886⟩
  · intro a ha b hb hab
    have hA : hstrict.localInverse f2 _ _ w579870 (f2 a) = a := w598214 ha.2
    have hB' : hstrict.localInverse f2 _ _ w579870 (f2 b) = b := w598214 hb.2
    rw [← hA, hab, hB']
  · intro χ w358694 w221749
    exact ⟨(h1 χ w358694.1.1.1.1 w221749.1.1).1, (h2 χ w358694.1.1.2 w221749.1.2).1,
      (h2 χ w358694.1.1.2 w221749.1.2).2, (h3 χ w358694.1.2 w221749.2).1⟩
  · intro z hz hg
    obtain ⟨χ, w358694, w221749⟩ := e1 z hz.1.1.1.1 hg
    refine ⟨χ, w358694, ?_⟩
    have : χ.1 y = f1 z := by
      rw [← w358694]
      exact (h1 χ (w358694 ▸ hz.1.1.1.1) w221749).1
    rw [this]
    exact hz.1.1.1.2

end w383983

theorem w383983 : w751458 := by
  intro G hB F K _ _ _ _ hK σ t u s d ht hd hu
  classical
  obtain ⟨hfin, -, hbij⟩ := G.w572472 F K hK.1
  have := hfin t ht
  have : Algebra.IsAlgebraic (IntermediateField.adjoin F {t}) K :=
    Algebra.IsAlgebraic.of_finite _ _
  have : CharZero (IntermediateField.adjoin F {t}) :=
    charZero_of_injective_algebraMap (algebraMap F (IntermediateField.adjoin F {t})).injective
  have : Algebra.IsSeparable (IntermediateField.adjoin F {t}) K :=
    Algebra.IsAlgebraic.isSeparable_of_perfectField
  obtain ⟨y, hy⟩ := Field.exists_primitive_element (IntermediateField.adjoin F {t}) K
  have w722735 : IntermediateField.adjoin F {t, y} = ⊤ := by
    rw [← IntermediateField.adjoin_simple_adjoin_simple, hy, IntermediateField.restrictScalars_top]
  have hsep := hbij t ⟨ht, inferInstance⟩
  obtain ⟨w738747, hdy⟩ := hsep.2 (KaehlerDifferential.D F K y)
  obtain ⟨w398810, hds⟩ := hsep.2 (KaehlerDifferential.D F K s)
  choose U V w971534 w338389 fs hUo hVo htU hyV hfy hfu w596599 hinj w107972 hex using
    fun χ₀ => w383983.w667821 hB hK σ ht w722735 hd hu hdy.symm hds.symm χ₀
  by_cases hE : IsEmpty (v106995 K σ)
  · refine ⟨fun _ => ∅, fun _ => id, fun _ => id, fun _ => id,
      { toFun := fun χ => hE.elim χ, invFun := fun x => (Set.notMem_empty _ x.2.2).elim,
        left_inv := fun χ => hE.elim χ, right_inv := fun x => (Set.notMem_empty _ x.2.2).elim },
      fun n => ⟨MeasurableSet.empty, Set.injOn_empty _, continuousOn_empty _,
        continuousOn_empty _, fun z hz => (Set.notMem_empty _ hz).elim⟩, fun χ => hE.elim χ⟩
  rw [not_isEmpty_iff] at hE
  obtain ⟨T, w236722, hTU⟩ := TopologicalSpace.isOpen_iUnion_countable (fun χ₀ => U χ₀ ×ˢ V χ₀)
    fun χ₀ => (hUo χ₀).prod (hVo χ₀)
  have hcov : ∀ χ : v106995 K σ, ∃ χ₀ ∈ T, χ.1 t ∈ U χ₀ ∧ χ.1 y ∈ V χ₀ := by
    intro χ
    have h : (χ.1 t, χ.1 y) ∈ ⋃ χ₀, U χ₀ ×ˢ V χ₀ := Set.mem_iUnion.2 ⟨χ, htU χ, hyV χ⟩
    rw [← hTU] at h
    obtain ⟨i, w941877, hi⟩ := Set.mem_iUnion₂.1 h
    exact ⟨i, w941877, hi.1, hi.2⟩
  have w172530 : T.Nonempty := by
    obtain ⟨χ⟩ := hE
    obtain ⟨χ₀, h, -⟩ := hcov χ
    exact ⟨χ₀, h⟩
  obtain ⟨g, hg⟩ := w236722.exists_eq_range w172530
  have hcov' : ∀ χ : v106995 K σ, ∃ n, χ.1 t ∈ U (g n) ∧ χ.1 y ∈ V (g n) := by
    intro χ
    obtain ⟨χ₀, hT, h⟩ := hcov χ
    rw [hg] at hT
    obtain ⟨n, rfl⟩ := hT
    exact ⟨n, h⟩
  let M : ℕ → Set ℂ := fun n => {z | z ∈ U (g n) ∧ z ∈ w383983.w630204 σ ∧
    ∀ k < n, ¬ (z ∈ U (g k) ∧ w971534 (g n) z ∈ V (g k))}
  have hmem : ∀ χ : v106995 K σ, χ.1 t ∈ M (Nat.find (hcov' χ)) := by
    intro χ
    have sp := Nat.find_spec (hcov' χ)
    refine ⟨sp.1, w383983.w637956 χ ht,
      fun k hk h => Nat.find_min (hcov' χ) hk ⟨h.1, ?_⟩⟩
    rw [(w107972 _ χ sp.1 sp.2).1]
    exact h.2
  let e : v106995 K σ ≃ Σ n, M n :=
    { toFun := fun χ => ⟨Nat.find (hcov' χ), χ.1 t, hmem χ⟩
      invFun := fun x => Classical.choose (hex (g x.1) x.2.1 x.2.2.1 x.2.2.2.1)
      left_inv := by
        intro χ
        have sp := Nat.find_spec (hcov' χ)
        have hc := Classical.choose_spec
          (hex (g (Nat.find (hcov' χ))) (χ.1 t) (hmem χ).1 (hmem χ).2.1)
        refine w383983.w948445 w722735 hc.1 ?_
        have ht' : (Classical.choose
            (hex (g (Nat.find (hcov' χ))) (χ.1 t) (hmem χ).1 (hmem χ).2.1)).1 t ∈
            U (g (Nat.find (hcov' χ))) := by
          rw [hc.1]
          exact sp.1
        rw [(w107972 _ _ ht' hc.2).1, hc.1, ← (w107972 _ χ sp.1 sp.2).1]
      right_inv := by
        rintro ⟨n, z, hz⟩
        have hc := Classical.choose_spec (hex (g n) z hz.1 hz.2.1)
        set χ := Classical.choose (hex (g n) z hz.1 hz.2.1)
        have hP : χ.1 t ∈ U (g n) ∧ χ.1 y ∈ V (g n) := ⟨by rw [hc.1]; exact hz.1, hc.2⟩
        have w623877 : Nat.find (hcov' χ) = n := by
          refine le_antisymm (Nat.find_min' _ hP) ?_
          by_contra hle
          have hlt := not_le.1 hle
          have sp := Nat.find_spec (hcov' χ)
          refine hz.2.2 _ hlt ⟨by rw [← hc.1]; exact sp.1, ?_⟩
          rw [← hc.1, ← (w107972 _ χ hP.1 hP.2).1]
          exact sp.2
        exact Sigma.subtype_ext w623877 hc.1 }
  refine ⟨M, fun n => w338389 (g n), fun n => deriv (w338389 (g n)), fun n => fs (g n), e, ?_, ?_⟩
  · intro n
    have hM : M n = U (g n) ∩ w383983.w630204 σ ∩
        ⋂ k, ⋂ (_ : k < n), (U (g n) ∩ U (g k) ∩ w971534 (g n) ⁻¹' V (g k))ᶜ := by
      ext z
      simp only [M, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Set.mem_compl_iff,
        Set.mem_preimage]
      exact ⟨fun ⟨a, b, c⟩ => ⟨⟨a, b⟩, fun k hk h => c k hk ⟨h.1.2, h.2⟩⟩,
        fun ⟨⟨a, b⟩, c⟩ => ⟨a, b, fun k hk h => c k hk ⟨⟨a, h.1⟩, h.2⟩⟩⟩
    refine ⟨?_, (hinj (g n)).mono fun z hz => hz.1, (w596599 (g n)).mono fun z hz => hz.1,
      ((hfu (g n)).deriv (hUo (g n))).continuousOn.mono fun z hz => hz.1,
      fun z hz => ((hfu (g n)).differentiableAt ((hUo (g n)).mem_nhds hz.1)).hasDerivAt⟩
    rw [hM]
    refine ((hUo _).measurableSet.inter (w383983.w228984 σ)).inter
      (MeasurableSet.iInter fun k => MeasurableSet.iInter fun _ => MeasurableSet.compl ?_)
    exact (((hfy _).mono Set.inter_subset_left).isOpen_inter_preimage
      ((hUo _).inter (hUo _)) (hVo _)).measurableSet
  · intro χ
    have sp := Nat.find_spec (hcov' χ)
    exact ⟨rfl, (w107972 _ χ sp.1 sp.2).2⟩

end w439130.w285463
