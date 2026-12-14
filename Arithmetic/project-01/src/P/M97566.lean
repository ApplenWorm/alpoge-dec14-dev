module
public import P.M50325

@[expose] public section

noncomputable section

namespace w439130.w611278

private theorem w631756 {R S : Type*} [CommRing R] [IsDomain R]
    [CommRing S] [IsDomain S] (e : R ≃+* S) [IsDiscreteValuationRing R] :
    IsDiscreteValuationRing S := by
  have : IsPrincipalIdealRing S := IsPrincipalIdealRing.of_surjective e.toRingHom e.surjective
  have : IsLocalRing S := IsLocalRing.of_surjective' e.toRingHom e.surjective
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
  have w713276 : IsLocalRing.maximalIdeal S ≠ ⊥ := by
    intro h
    have hmem : e ϖ ∈ IsLocalRing.maximalIdeal S := by
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, isUnit_map_iff]
      exact hϖ.not_isUnit
    rw [h, Ideal.mem_bot, EmbeddingLike.map_eq_zero_iff] at hmem
    exact hϖ.ne_zero hmem
  exact { not_a_field' := w713276 }

private theorem w670957 {R S : Type*} [CommRing R] [CommRing S] (g : S ≃+* R)
    (p : Polynomial S) (x : S) : (p.map g.toRingHom).eval (g x) = g (p.eval x) := by
  rw [Polynomial.eval_map]
  exact Polynomial.eval₂_at_apply (g : S →+* R) x

private theorem w987660 {R S : Type*} [CommRing R] [CommRing S]
    (e : R ≃+* S) [HenselianLocalRing R] : HenselianLocalRing S := by
  have : Nontrivial S := e.injective.nontrivial
  have : IsLocalRing S := IsLocalRing.of_surjective' e.toRingHom e.surjective
  have hmem : ∀ x : S,
      e.symm x ∈ IsLocalRing.maximalIdeal R ↔ x ∈ IsLocalRing.maximalIdeal S := by
    intro x
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, IsLocalRing.mem_maximalIdeal,
      mem_nonunits_iff, isUnit_map_iff]
  refine ⟨fun f hf a₀ h₁ h₂ => ?_⟩
  obtain ⟨b, hb, hb'⟩ := HenselianLocalRing.is_henselian (f.map e.symm.toRingHom)
    (hf.map _) (e.symm a₀) (by
      rw [w670957]; exact (hmem _).2 h₁) (by
      rw [Polynomial.derivative_map, w670957]
      exact (isUnit_map_iff e.symm _).2 h₂)
  have hf' : f = (f.map e.symm.toRingHom).map e.toRingHom := by
    rw [Polynomial.map_map]; ext n; simp
  refine ⟨e b, ?_, ?_⟩
  · rw [hf', Polynomial.IsRoot, w670957, hb.eq_zero, map_zero]
  · rw [← hmem, map_sub, RingEquiv.symm_apply_apply]
    exact hb'

theorem w948300 : w214505 := by
  intro h L' K' _ _ _ _ F O w257657 hfin D hDF w463900
  obtain ⟨M, _, _, _, _, w576432, E, w939101, w174694, hFE, hDE, w820104, w109179, w138262⟩ :=
    h L' K' F O w257657 hfin D hDF w463900
  have : CharZero K' := charZero_of_injective_algebraMap (algebraMap L' K').injective
  have : CharZero M := charZero_of_injective_algebraMap (algebraMap L' M).injective
  obtain ⟨α, hα⟩ := Field.exists_primitive_element F K'
  have w621429 : ∀ y : F, algebraMap K' M y ∈ E := fun y => hFE ⟨y, y.2, rfl⟩
  let φ : F →+* E := ((algebraMap K' M).comp (algebraMap F K')).codRestrict E w621429
  have hφ : (algebraMap E M).comp φ = (algebraMap K' M).comp (algebraMap F K') := rfl
  have w229893 : IsIntegral F α := Algebra.IsIntegral.isIntegral α
  have w931121 : Polynomial.aeval (algebraMap K' M α) ((minpoly F α).map φ) = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_map, hφ, ← Polynomial.hom_eval₂,
      ← Polynomial.aeval_def, minpoly.aeval, map_zero]
  have hint : IsIntegral E (algebraMap K' M α) :=
    ⟨(minpoly F α).map φ, (minpoly.monic w229893).map φ, by simpa [Polynomial.aeval_def] using w931121⟩
  let S : IntermediateField E M := IntermediateField.adjoin E {algebraMap K' M α}
  have : FiniteDimensional E S := IntermediateField.adjoin.finiteDimensional hint
  have w825365 : ∀ x : K', algebraMap K' M x ∈ S := by
    let T : IntermediateField L' K' :=
      (S.restrictScalars L').comap (IsScalarTower.toAlgHom L' K' M)
    have w601808 : F ≤ T := fun y hy => S.algebraMap_mem ⟨_, w621429 ⟨y, hy⟩⟩
    have w910092 : α ∈ IntermediateField.extendScalars w601808 :=
      show algebraMap K' M α ∈ S from IntermediateField.mem_adjoin_simple_self E _
    intro x
    have hle : IntermediateField.adjoin F {α} ≤ IntermediateField.extendScalars w601808 :=
      IntermediateField.adjoin_simple_le_iff.2 w910092
    exact hle (hα ▸ IntermediateField.mem_top : x ∈ IntermediateField.adjoin F {α})
  let ιS : K' →+* S := (algebraMap K' M).codRestrict S w825365
  let _ : Algebra K' S := ιS.toAlgebra
  have : IsScalarTower L' K' S := IsScalarTower.of_algebraMap_eq fun c =>
    Subtype.ext (IsScalarTower.algebraMap_apply L' K' M c)
  let _ : Differential E := ⟨w939101.restrictScalars ℤ⟩
  let _ : Differential S := Differential.differentialFiniteDimensional E S
  have : DifferentialAlgebra E S := Differential.differentialAlgebraFiniteDimensional
  have w197245 : ∀ e : E, Differential.deriv (algebraMap E S e) = algebraMap E S (w939101 e) :=
    fun e => DifferentialAlgebra.deriv_algebraMap e
  have hL : ∀ c : L', Differential.deriv (algebraMap L' S c) = 0 := by
    intro c
    rw [IsScalarTower.algebraMap_apply L' E S, w197245, Derivation.map_algebraMap, map_zero]
  let D₁ : Derivation L' S S := Derivation.mk'
    { toFun := fun x => Differential.deriv x
      map_add' := fun a b => map_add _ a b
      map_smul' := fun c x => by
        simp [Algebra.smul_def, Derivation.leibniz, hL] }
    (fun a b => Derivation.leibniz _ a b)
  have w855273 : ∀ e : E, D₁ (algebraMap E S e) = algebraMap E S (w939101 e) := w197245
  have w459559 : ∀ y : F, D₁ (algebraMap K' S y) = algebraMap K' S (D y) := by
    intro y
    have hy : algebraMap K' S (y : K') = algebraMap E S (φ y) := rfl
    rw [hy, w855273]
    exact Subtype.ext (hDE y (w621429 y))
  let _ : Algebra F S := ((algebraMap K' S).comp (algebraMap F K')).toAlgebra
  have : IsScalarTower F K' S := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have w550066 : ∀ c : F, D₁ (algebraMap K' S (algebraMap F K' c)) =
      algebraMap K' S (D (algebraMap F K' c)) := w459559
  let d : Derivation F K' S := Derivation.mk'
    { toFun := fun z => D₁ (algebraMap K' S z) - algebraMap K' S (D z)
      map_add' := fun a b => by simp only [map_add]; abel
      map_smul' := fun c z => by
        show D₁ (algebraMap K' S (c • z)) - algebraMap K' S (D (c • z)) =
          c • (D₁ (algebraMap K' S z) - algebraMap K' S (D z))
        have e2 : ∀ s : S, c • s = algebraMap K' S (algebraMap F K' c) * s := fun s => rfl
        rw [Algebra.smul_def c z, e2]
        simp only [map_mul, Derivation.leibniz, smul_eq_mul, w550066, map_add]
        ring }
    (fun a b => by
      show D₁ (algebraMap K' S (a * b)) - algebraMap K' S (D (a * b)) =
        a • (D₁ (algebraMap K' S b) - algebraMap K' S (D b)) +
          b • (D₁ (algebraMap K' S a) - algebraMap K' S (D a))
      simp only [smul_eq_mul, Algebra.smul_def, map_mul, Derivation.leibniz, map_add]
      ring)
  have w579870 : ∀ x : K', d x = 0 := by
    intro x
    have hsep : (minpoly F x).Separable := Algebra.IsSeparable.isSeparable F x
    have h0 := d.map_aeval (minpoly F x) x
    rw [minpoly.aeval, map_zero, Algebra.smul_def] at h0
    have w713276 := hsep.aeval_derivative_ne_zero (minpoly.aeval F x)
    exact (mul_eq_zero.1 h0.symm).resolve_left ((map_ne_zero _).2 w713276)
  have w731726 : ∀ z : K', D₁ (algebraMap K' S z) = algebraMap K' S (D z) :=
    fun z => sub_eq_zero.1 (w579870 z : D₁ (algebraMap K' S z) - algebraMap K' S (D z) = 0)
  let F₁ : IntermediateField L' S := (⊥ : IntermediateField E S).restrictScalars L'
  let O₁ : ValuationSubring S := w576432.comap (algebraMap S M)
  have w594638 : ∀ y : S, y ∈ F₁ ↔ ∃ e : E, algebraMap E S e = y :=
    fun y => IntermediateField.mem_bot
  let ψ : E →+* F₁ := (algebraMap E S).codRestrict F₁ (fun e => (w594638 _).2 ⟨e, rfl⟩)
  have hψ : Function.Bijective ψ := ⟨ψ.injective, fun y => by
    obtain ⟨e, he⟩ := (w594638 y).1 y.2
    exact ⟨e, Subtype.ext he⟩⟩
  let g : w576432.comap (algebraMap E M) →+* O₁.comap (algebraMap F₁ S) :=
    ψ.restrict _ _ (fun x hx => hx)
  have hg : Function.Bijective g := ⟨fun x y hxy => Subtype.ext (hψ.1 (congrArg Subtype.val hxy)),
    fun y => by
      obtain ⟨e, he⟩ := hψ.2 y.1
      have hy := y.2
      rw [← he] at hy
      exact ⟨⟨e, hy⟩, Subtype.ext he⟩⟩
  let eqv := RingEquiv.ofBijective g hg
  have hfr : Module.finrank F₁ S = Module.finrank E S := IntermediateField.finrank_bot'
  refine ⟨S, inferInstance, inferInstance, inferInstance, inferInstance, O₁, D₁, F₁, ?_, w731726,
    w631756 eqv, w987660 eqv, ?_, ?_, ?_, ?_⟩
  · ext x
    show algebraMap K' M x ∈ w576432 ↔ x ∈ O
    rw [← w174694]
    rfl
  · exact Module.finite_of_finrank_pos (hfr ▸ Module.finrank_pos)
  · rw [hfr]
    calc Module.finrank E S = (minpoly E (algebraMap K' M α)).natDegree :=
          IntermediateField.adjoin.finrank hint
      _ ≤ ((minpoly F α).map φ).natDegree := Polynomial.natDegree_le_of_dvd
          (minpoly.dvd E _ w931121) ((Polynomial.map_ne_zero_iff φ.injective).2 (minpoly.ne_zero w229893))
      _ = (minpoly F α).natDegree := Polynomial.natDegree_map φ
      _ ≤ Module.finrank F K' := minpoly.natDegree_le α
  · intro y hy
    obtain ⟨e, rfl⟩ := (w594638 y).1 hy
    rw [w855273]
    exact (w594638 _).2 ⟨_, rfl⟩
  · intro y hy hy0
    obtain ⟨e, rfl⟩ := (w594638 y).1 hy
    have he0 : e ≠ 0 := by rintro rfl; exact hy0 (map_zero _)
    rw [w855273, ← map_inv₀, ← map_mul]
    exact w138262 e he0

end w439130.w611278
