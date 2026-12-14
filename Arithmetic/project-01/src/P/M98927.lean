import P.M33616
set_option maxSynthPendingDepth 3

set_option autoImplicit false

namespace w955610.w288298
open MvPolynomial IntermediateField E291425
noncomputable section
variable {k Ω K ι σ τ : Type} [Field k] [Field Ω] [Field K] [Algebra k Ω] [Algebra k K]

variable (k) in
def v207062 (s : Set Ω) : IntermediateField k Ω := (algebraicClosure (adjoin k s) Ω).restrictScalars k
theorem w471765 {s : Set Ω} {a : Ω} : a ∈ v207062 k s ↔ IsAlgebraic (adjoin k s) a := mem_algebraicClosure_iff
instance w578825 [IsAlgClosed Ω] (s : Set Ω) : IsAlgClosed (v207062 k s) :=
  (algebraicClosure.isAlgClosure (adjoin k s) Ω).isAlgClosed
theorem w242535 {s s' : Set Ω} (h : s ⊆ v207062 k s') : v207062 k s ≤ v207062 k s' := by
  intro a ha
  rw [w471765] at ha ⊢
  have hle : adjoin k s ≤ v207062 k s' := adjoin_le_iff.mpr h
  have h1 : IsAlgebraic (v207062 k s') a :=
    IsAlgebraic.tower_top_of_subalgebra_le (A := (adjoin k s).toSubalgebra) (B := (v207062 k s').toSubalgebra) hle ha
  have h2 : IsAlgebraic (algebraicClosure (adjoin k s') Ω) a := h1
  exact h2.restrictScalars (adjoin k s')
theorem w694755 (j : Ω →ₐ[k] K) (s : Set Ω) (a : Ω) : j a ∈ v207062 k (j '' s) ↔ a ∈ v207062 k s := by
  rw [w471765, w471765, ← adjoin_map]
  exact isAlgebraic_ringHom_iff_of_comp_eq (equivMap (adjoin k s) j) j j.injective (by ext; rfl)
theorem w099437 (j : Ω →ₐ[k] K) (s : Set Ω) : v159054 k (j '' s) = v159054 k s := by
  rw [v159054, v159054, ← adjoin_map]
  exact ((adjoin k s).equivMap j).trdeg_eq.symm
theorem w365420 {s : Set Ω} (hs : s.Finite) : ∃ n : ℕ, v159054 k s = n := by
  have : Algebra.EssFiniteType k (adjoin k s) := essFiniteType_iff.mpr (fg_adjoin_of_finite hs)
  exact Cardinal.lt_aleph0.mp (trdeg_lt_aleph0 k (adjoin k s))
theorem w654514 (s s' : Set Ω) : v159054 k (s ∪ s') = v159054 k s + v159054 (adjoin k s) s' := by
  have : FaithfulSMul (adjoin k s) (adjoin (adjoin k s) s') :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (RingHom.injective _)
  unfold v159054
  rw [trdeg_add_eq k (adjoin k s) (A := adjoin (adjoin k s) s'), ← adjoin_adjoin_left]
  rfl
theorem w913263 {s s' : Set Ω} (h : s ⊆ v207062 k s') : v159054 k s ≤ v159054 k s' := by
  let E := adjoin k s'
  let L := algebraicClosure E Ω
  have hle : ∀ x ∈ adjoin k s, x ∈ L := fun _ hx => (adjoin_le_iff.mpr h : adjoin k s ≤ v207062 k s') hx
  let f : adjoin k s →ₐ[k] L :=
    { toFun := fun x => ⟨x.1, hle x.1 x.2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl
      commutes' := fun _ => rfl }
  have hf : Function.Injective f := fun x y hxy => Subtype.ext (congrArg Subtype.val hxy :)
  have h1 : v159054 k s ≤ Algebra.trdeg k L := trdeg_le_of_injective f hf
  have : FaithfulSMul k E := (faithfulSMul_iff_algebraMap_injective k E).mpr (algebraMap k E).injective
  have : FaithfulSMul E L := (faithfulSMul_iff_algebraMap_injective E L).mpr (algebraMap E L).injective
  have h2 : Algebra.trdeg k E + Algebra.trdeg E L = Algebra.trdeg k L := trdeg_add_eq k E
  rw [trdeg_eq_zero (R := E) (A := L), add_zero] at h2
  exact h1.trans h2.ge
theorem w588051 {E E' : IntermediateField k Ω} (h : E ≤ E') (s : Set Ω) : v159054 E' s ≤ v159054 E s := by
  set A := adjoin E' s
  let t : Set A := Subtype.val ⁻¹' s
  have htop : adjoin E' t = ⊤ := by
    apply lift_injective
    rw [lift_adjoin, lift_top, Set.image_preimage_eq_inter_range, Subtype.range_coe_subtype]
    exact le_antisymm (adjoin_le_iff.mpr fun x hx => subset_adjoin E' s hx.1)
      (adjoin_le_iff.mpr fun x hx => subset_adjoin E' _ ⟨hx, subset_adjoin E' s hx⟩)
  have : Algebra.IsAlgebraic (Algebra.adjoin E' t) A := by
    rw [← isAlgebraic_adjoin_iff_top]
    constructor
    intro x
    have hx : x ∈ adjoin E' t := htop ▸ IntermediateField.mem_top
    exact isAlgebraic_algebraMap (⟨x, hx⟩ : adjoin E' t)
  have : FaithfulSMul E' A := (faithfulSMul_iff_algebraMap_injective E' A).mpr (algebraMap E' A).injective
  obtain ⟨b, hbt, hb⟩ := exists_isTranscendenceBasis_subset (R := E') t
  let : Algebra E E' := (IntermediateField.inclusion h).toRingHom.toAlgebra
  have : IsScalarTower E E' Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have w976298 : AlgebraicIndependent E (fun x : b => ((x : A) : Ω)) :=
    (hb.1.map' (f := A.val) Subtype.val_injective).restrictScalars (RingHom.injective _)
  let f : b → adjoin E s := fun x => ⟨((x : A) : Ω), subset_adjoin E s (hbt x.2)⟩
  have hf : AlgebraicIndependent E f := AlgebraicIndependent.of_comp (adjoin E s).val w976298
  rw [v159054, v159054, ← hb.cardinalMk_eq_trdeg]
  exact hf.cardinalMk_le_trdeg
theorem w819514 (R S A : Type) [Field R] [Field S] [Field A] [Algebra R S]
    [Algebra S A] [Algebra R A] [IsScalarTower R S A] [Algebra.IsAlgebraic R S] :
    Algebra.trdeg S A = Algebra.trdeg R A := by
  rw [← trdeg_add_eq R S (A := A), trdeg_eq_zero (R := R) (A := S), zero_add]

theorem w887786 (R S A : Type) [Field R] [Field S] [Field A] [Algebra R S]
    [Algebra S A] [Algebra R A] [IsScalarTower R S A] [Algebra.IsAlgebraic S A] :
    Algebra.trdeg R S = Algebra.trdeg R A := by
  rw [← trdeg_add_eq R S (A := A), trdeg_eq_zero (R := S) (A := A), add_zero]

theorem w936731 (s₀ s : Set Ω) : v159054 (v207062 k s₀) s = v159054 (adjoin k s₀) s := by
  set E := adjoin k s₀
  set L := v207062 k s₀
  have w974015 : E ≤ L := fun x hx => w471765.2 (isAlgebraic_algebraMap (⟨x, hx⟩ : E))
  let _ : Algebra E L := (IntermediateField.inclusion w974015).toRingHom.toAlgebra
  have : IsScalarTower E L Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Algebra.IsAlgebraic E L := ⟨fun x =>
    (isAlgebraic_algHom_iff (IsScalarTower.toAlgHom E L Ω) Subtype.val_injective).1 (w471765.1 x.2)⟩
  set F := IntermediateField.adjoin L s
  set F' := IntermediateField.adjoin E s
  have hle : F' ≤ F.restrictScalars E :=
    IntermediateField.adjoin_le_iff.2 fun x hx => IntermediateField.subset_adjoin L s hx
  let _ : Algebra F' F := ((IntermediateField.inclusion hle).toRingHom : F' →+* F).toAlgebra
  have : IsScalarTower E F' F := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower F' F Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hF : F.toSubfield ≤ (algebraicClosure F' Ω).toSubfield := by
    rw [IntermediateField.adjoin_toSubfield, Subfield.closure_le]
    rintro x (⟨y, rfl⟩ | hx)
    · exact mem_algebraicClosure_iff.2 ((w471765.1 y.2).tower_top F')
    · exact mem_algebraicClosure_iff.2
        (isAlgebraic_algebraMap (⟨x, IntermediateField.subset_adjoin E s hx⟩ : F'))
  have : Algebra.IsAlgebraic F' F := ⟨fun z =>
    (isAlgebraic_algHom_iff (IsScalarTower.toAlgHom F' F Ω) Subtype.val_injective).1
      (mem_algebraicClosure_iff.1 (hF z.2))⟩
  unfold v159054
  rw [w819514 E L F, ← w887786 E F' F]
theorem w159490 (s : Set Ω) : s ⊆ v207062 k s := fun a ha =>
  w471765.2 (isAlgebraic_algebraMap (⟨a, subset_adjoin k s ha⟩ : adjoin k s))

theorem w050814 {n : ℕ} {x : Cardinal} (h : (n : Cardinal) + x ≤ n) : x = 0 := by
  have hx : x < Cardinal.aleph0 := (le_add_self.trans h).trans_lt Cardinal.natCast_lt_aleph0
  obtain ⟨m, rfl⟩ := Cardinal.lt_aleph0.1 hx
  have : n + m ≤ n := by exact_mod_cast h
  have : m = 0 := by omega
  simp [this]

theorem w612246 {s s' : Set Ω} (hs' : s'.Finite) (h : s ⊆ v207062 k s') (ht : v159054 k s' ≤ v159054 k s) : v207062 k s = v207062 k s' := by
  refine le_antisymm (w242535 h) (w242535 ?_)
  obtain ⟨n, hn⟩ := w365420 (k := k) hs'
  have hss : v159054 k s = n := le_antisymm (hn ▸ w913263 h) (hn ▸ ht)
  have hu : v159054 k (s ∪ s') ≤ v159054 k s' :=
    w913263 (Set.union_subset h (w159490 s'))
  rw [w654514, hss, hn] at hu
  have h0 : v159054 (adjoin k s) s' = 0 := w050814 hu
  have halg : Algebra.IsAlgebraic (adjoin k s) (adjoin (adjoin k s) s') :=
    trdeg_eq_zero_iff.1 h0
  intro a ha
  exact w471765.2 ((IntermediateField.isAlgebraic_adjoin_iff_isAlgebraic _ _).1 halg a ha)
theorem w985020 [CharZero k] [IsAlgClosed Ω] (E : IntermediateField k Ω) {a : Ω} (ha : IsAlgebraic E a)
    (h : ∀ φ : Ω ≃ₐ[k] Ω, (∀ x ∈ E, φ x = x) → φ a = a) : a ∈ E := by
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap k E).injective
  have hsep : IsSeparable E a := (minpoly.irreducible ha.isIntegral).separable
  have hc := w955610.D.w770642 (k := E) (Ω := Ω) (fun _ : Unit => a) (fun _ => hsep)
  have w181343 : {y' : Unit → Ω | ∃ τ : Ω ≃ₐ[E] Ω, y' = τ ∘ fun _ => a} = {fun _ => a} := by
    ext y'
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨τ, rfl⟩
      funext u
      exact h (τ.restrictScalars k) fun x hx => τ.commutes ⟨x, hx⟩
    · rintro rfl
      exact ⟨AlgEquiv.refl, rfl⟩
  rw [w181343, Set.ncard_singleton, Set.range_const] at hc
  have hbot : adjoin E {a} = ⊥ := IntermediateField.finrank_eq_one_iff.mp hc.symm
  have ha' : a ∈ (⊥ : IntermediateField E Ω) := hbot ▸ mem_adjoin_simple_self E a
  obtain ⟨x, rfl⟩ := IntermediateField.mem_bot.mp ha'
  exact x.2
theorem w969775 [IsAlgClosed Ω] (E : IntermediateField k Ω) {g r : Ω} (hg : IsAlgebraic E g)
    (hr : Polynomial.aeval r (minpoly E g) = 0) : ∃ φ : Ω ≃ₐ[k] Ω, (∀ x ∈ E, φ x = x) ∧ φ g = r := by
  let L := algebraicClosure E Ω
  have : Module.IsTorsionFree E L := DivisionSemiring.to_moduleIsTorsionFree
  have : IsAlgClosed L := (algebraicClosure.isAlgClosure E Ω).isAlgClosed
  have w977443 : g ∈ L := mem_algebraicClosure_iff.2 hg
  have w975158 : r ∈ L :=
    mem_algebraicClosure_iff.2 ⟨minpoly E g, minpoly.ne_zero hg.isIntegral, hr⟩
  have w159613 : minpoly E (⟨g, w977443⟩ : L) = minpoly E g :=
    (minpoly.algebraMap_eq (algebraMap L Ω).injective _).symm
  have w041168 : Polynomial.aeval (⟨r, w975158⟩ : L) (minpoly E (⟨g, w977443⟩ : L)) = 0 := by
    rw [w159613]
    apply (algebraMap L Ω).injective
    rw [← Polynomial.aeval_algebraMap_apply, map_zero]
    exact hr
  obtain ⟨ψ, hψ⟩ := IntermediateField.exists_algHom_of_splits_of_aeval (F := E) (E := L) (K := L)
    (fun x => ⟨Algebra.IsIntegral.isIntegral x, IsAlgClosed.splits _⟩) w041168
  let τ : L ≃ₐ[E] L := AlgEquiv.ofBijective ψ (Algebra.IsAlgebraic.algHom_bijective ψ)
  obtain ⟨τ', hτ'⟩ := D.w038346 L τ
  refine ⟨τ'.restrictScalars k, fun x hx => ?_, ?_⟩
  · simpa using τ'.commutes ⟨x, hx⟩
  · have := hτ' ⟨g, w977443⟩
    simp only [τ, AlgEquiv.ofBijective_apply, hψ] at this
    simpa using this
theorem w972500 [IsAlgClosed Ω] (E : IntermediateField k Ω) {g : Ω} (hg : IsAlgebraic E g) (h0 : g ≠ 0) :
    ∃ (n : ℕ) (g' : Ω), 0 < n ∧ g' ∈ E ∧ g' ≠ 0 ∧ ∀ O : ValuationSubring Ω,
      (∀ φ : Ω ≃ₐ[k] Ω, (∀ x ∈ E, φ x = x) → O.valuation (φ g) = O.valuation g) → O.valuation g' = O.valuation g ^ n := by
  classical
  have hi : IsIntegral E g := hg.isIntegral
  set p := (minpoly E g).map (algebraMap E Ω) with hp
  have w217862 : p.Splits := IsAlgClosed.splits p
  refine ⟨(minpoly E g).natDegree, algebraMap E Ω ((minpoly E g).coeff 0), minpoly.natDegree_pos hi,
    SetLike.coe_mem _, ?_, ?_⟩
  · exact (map_ne_zero_iff _ (algebraMap E Ω).injective).2 (minpoly.coeff_zero_ne_zero hi h0)
  intro O hO
  have w432456 : ∀ r ∈ p.roots, O.valuation r = O.valuation g := by
    intro r hr
    have hr' : Polynomial.aeval r (minpoly E g) = 0 := by
      rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
      exact (Polynomial.mem_roots'.1 hr).2
    obtain ⟨φ, w730344, hφ⟩ := w969775 E hg hr'
    rw [← hφ]
    exact hO φ w730344
  have hc : algebraMap E Ω ((minpoly E g).coeff 0) = (-1) ^ p.natDegree * p.roots.prod := by
    rw [← Polynomial.coeff_map]
    exact w217862.coeff_zero_eq_prod_roots_of_monic ((minpoly.monic hi).map _)
  have hcard : Multiset.card p.roots = (minpoly E g).natDegree := by
    rw [← w217862.natDegree_eq_card_roots, hp, Polynomial.natDegree_map]
  rw [hc, map_mul, map_pow, Valuation.map_neg, map_one, one_pow, one_mul, map_multiset_prod,
    Multiset.map_congr rfl w432456, Multiset.map_const', Multiset.prod_replicate, hcard]

theorem w188053 [Finite ι] (y : ι → Ω) : (v343061 y).Finite :=
  (Set.finite_range fun p : ι × ι => y p.1 / y p.2).subset fun _ ⟨i, j, h⟩ => ⟨(i, j), h.symm⟩
theorem w949402 (y : ι → Ω) {c : Ω} (hc : c ≠ 0) : v343061 (c • y) = v343061 y := by
  ext a
  simp only [v343061, Set.mem_ofPred_eq, Pi.smul_apply, smul_eq_mul, mul_div_mul_left _ _ hc]
theorem w564734 (j : Ω →ₐ[k] K) (y : ι → Ω) : v343061 (j ∘ y) = j '' v343061 y := by
  ext a
  simp only [v343061, Set.mem_ofPred_eq, Set.mem_image, Function.comp_apply]
  constructor
  · rintro ⟨i, i', rfl⟩
    exact ⟨y i / y i', ⟨i, i', rfl⟩, map_div₀ j _ _⟩
  · rintro ⟨b, ⟨i, i', rfl⟩, rfl⟩
    exact ⟨i, i', map_div₀ j _ _⟩
theorem w847507 (φ : Ω →ₐ[k] Ω) (y : ι → Ω) (h : ∀ a ∈ v343061 y, φ a = a) :
    ∃ t : Ω, t ≠ 0 ∧ φ ∘ y = t • y := by
  by_cases hy : ∃ j, y j ≠ 0
  · obtain ⟨j, hj⟩ := hy
    have w591876 : φ (y j) ≠ 0 := (map_ne_zero φ).mpr hj
    refine ⟨φ (y j) / y j, div_ne_zero w591876 hj, ?_⟩
    funext i
    have hi : φ (y i / y j) = y i / y j := h _ ⟨i, j, rfl⟩
    rw [map_div₀] at hi
    simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul]
    rw [div_eq_div_iff w591876 hj] at hi
    field_simp
    linear_combination hi
  · push Not at hy
    refine ⟨1, one_ne_zero, ?_⟩
    funext i
    simp [hy i]
theorem w572139 {L : Type} [Field L] [Algebra k L] {y : σ → L}
    {a : MvPolynomial σ k} (ha : a ∈ w001567 k y) : aeval y a = 0 :=
  RingHom.mem_ker.mp ha

theorem w193174 {L : Type} [Field L] [Algebra k L] (y : σ → L) :
    Function.Injective
      (Ideal.Quotient.liftₐ (w001567 k y) (aeval y) fun _ => w572139) := by
  refine (injective_iff_map_eq_zero _).mpr fun q hq => ?_
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective q
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (RingHom.mem_ker.mpr hq)

theorem w844036 {L : Type} [Field L] [Algebra k L] (y : σ → L) (s : σ) :
    Ideal.Quotient.liftₐ (w001567 k y) (aeval y) (fun _ => w572139)
      (Ideal.Quotient.mk _ (X s)) = y s :=
  aeval_X y s

theorem v927822 {x : σ → Ω} {x' : σ → K} (h : w001567 k x = w001567 k x') : ∃ (K₀ : Type) (_ : Field K₀) (_ : Algebra k K₀)
    (x₀ : σ → K₀) (j : K₀ →ₐ[k] Ω) (j' : K₀ →ₐ[k] K), j ∘ x₀ = x ∧ j' ∘ x₀ = x' := by
  have : (w001567 k x).IsPrime := RingHom.ker_isPrime _
  let e := Ideal.quotientEquivAlgOfEq k h
  let g := (Ideal.Quotient.liftₐ (w001567 k x') (aeval x')
    fun _ => w572139).comp e.toAlgHom
  have hg : Function.Injective g := by
    rw [AlgHom.coe_comp]
    exact (w193174 x').comp e.injective
  refine ⟨FractionRing (MvPolynomial σ k ⧸ w001567 k x), inferInstance, inferInstance,
    fun s => algebraMap (MvPolynomial σ k ⧸ w001567 k x) (FractionRing (MvPolynomial σ k ⧸ w001567 k x))
      (Ideal.Quotient.mk (w001567 k x) (X s)),
    IsFractionRing.liftAlgHom (w193174 x), IsFractionRing.liftAlgHom hg, ?_, ?_⟩
  · funext s
    rw [Function.comp_apply, IsFractionRing.coe_liftAlgHom, IsFractionRing.lift_algebraMap]
    exact w844036 x s
  · funext s
    rw [Function.comp_apply, IsFractionRing.coe_liftAlgHom, IsFractionRing.lift_algebraMap]
    change g (Ideal.Quotient.mk (w001567 k x) (X s)) = x' s
    simp only [g, e, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, Ideal.quotientEquivAlgOfEq_mk]
    exact w844036 x' s

theorem v485645 [IsAlgClosed K] {x : σ → Ω} {x' : σ → K} (h : w001567 k x ≤ w001567 k x') : ∃ (O : ValuationSubring Ω) (hO : Over k O)
    (hx : ∀ s, x s ∈ O) (ξ : O →+* K), (∀ c, ξ ⟨_, hO c⟩ = algebraMap k K c) ∧ (∀ s, ξ ⟨x s, hx s⟩ = x' s) ∧
      ∀ a : O, ξ a = 0 ↔ O.valuation a < 1 := by
  let f : MvPolynomial σ k →+* Ω := (aeval x : MvPolynomial σ k →ₐ[k] Ω).toRingHom
  have w441061 : RingHom.ker f ≤ RingHom.ker (aeval x' : MvPolynomial σ k →ₐ[k] K).toRingHom := h
  let g : MvPolynomial σ k ⧸ RingHom.ker f →+* K := Ideal.Quotient.lift _ (aeval x').toRingHom w441061
  let w545084 : f.range →+* K := g.comp (RingHom.quotientKerEquivRange f).symm.toRingHom
  have w315680 : ∀ P, w545084 ⟨f P, f.mem_range_self P⟩ = aeval x' P := by
    intro P
    have hP : (RingHom.quotientKerEquivRange f).symm ⟨f P, f.mem_range_self P⟩ = Ideal.Quotient.mk _ P := by
      rw [RingEquiv.symm_apply_eq]; rfl
    change g ((RingHom.quotientKerEquivRange f).symm ⟨f P, f.mem_range_self P⟩) = _
    rw [hP]
    rfl
  obtain ⟨O, hR, ξ, hξ, hmax⟩ := w593874 f.range w545084
  have hO : Over k O := fun c => by
    have := hR (f.mem_range_self (C c))
    simpa [f] using this
  have hx : ∀ s, x s ∈ O := fun s => by
    have := hR (f.mem_range_self (X s))
    simpa [f] using this
  refine ⟨O, hO, hx, ξ, fun c => ?_, fun s => ?_, hmax⟩
  · have := hξ ⟨f (C c), f.mem_range_self (C c)⟩
    rw [w315680] at this
    simpa [f] using this
  · have := hξ ⟨f (X s), f.mem_range_self (X s)⟩
    rw [w315680] at this
    simpa [f] using this
theorem w195125 {O : ValuationSubring Ω} (hO : Over k O) (ξ : O →+* K) (hξ : ∀ c, ξ ⟨_, hO c⟩ = algebraMap k K c)
    {x : σ → Ω} (hx : ∀ s, x s ∈ O) (P : MvPolynomial σ k) :
    ∃ h : aeval x P ∈ O, ξ ⟨_, h⟩ = aeval (fun s => ξ ⟨x s, hx s⟩) P := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    have hc : aeval x (C c : MvPolynomial σ k) ∈ O := by rw [aeval_C]; exact hO c
    refine ⟨hc, ?_⟩
    have e : (⟨aeval x (C c : MvPolynomial σ k), hc⟩ : O) = ⟨_, hO c⟩ := Subtype.ext (aeval_C _ _)
    rw [e, hξ, aeval_C]
  | add p q ihp ihq =>
    obtain ⟨hp, f670928⟩ := ihp
    obtain ⟨hq, eq⟩ := ihq
    have hpq : aeval x (p + q) ∈ O := by rw [map_add]; exact add_mem hp hq
    refine ⟨hpq, ?_⟩
    have e : (⟨aeval x (p + q), hpq⟩ : O) = ⟨_, hp⟩ + ⟨_, hq⟩ := Subtype.ext (map_add _ _ _)
    rw [e, map_add, f670928, eq, map_add]
  | mul_X p n ihp =>
    obtain ⟨hp, f670928⟩ := ihp
    have hpn : aeval x (p * X n) ∈ O := by rw [map_mul, aeval_X]; exact mul_mem hp (hx n)
    refine ⟨hpn, ?_⟩
    have e : (⟨aeval x (p * X n), hpn⟩ : O) = ⟨_, hp⟩ * ⟨x n, hx n⟩ := by
      apply Subtype.ext; simp only [map_mul, aeval_X]; rfl
    rw [e, map_mul, f670928, map_mul, aeval_X]
theorem w599980 (k Ω : Type) [Field k] [Field Ω] [Algebra k Ω] : ∃ (K : Type) (_ : Field K) (_ : Algebra k K) (_ : Algebra Ω K)
    (_ : IsScalarTower k Ω K) (_ : IsAlgClosed K) (t : Fin 2 → K), AlgebraicIndependent Ω t := by
  let R := MvPolynomial (Fin 2) Ω
  let L := FractionRing R
  refine ⟨AlgebraicClosure L, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    IsScalarTower.toAlgHom Ω R (AlgebraicClosure L) ∘ X, ?_⟩
  refine (MvPolynomial.algebraicIndependent_X (R := Ω) (σ := Fin 2)).map' ?_
  have h : (algebraMap R (AlgebraicClosure L) : R → AlgebraicClosure L) =
      algebraMap L (AlgebraicClosure L) ∘ algebraMap R L := by
    rw [IsScalarTower.algebraMap_eq R L (AlgebraicClosure L), RingHom.coe_comp]
  rw [IsScalarTower.coe_toAlgHom', h]
  exact (algebraMap L (AlgebraicClosure L)).injective.comp (IsFractionRing.injective R L)

section val
variable [Fintype ι] [Fintype σ]
theorem w339438 (O : ValuationSubring Ω) (c : Ω) (y : ι → Ω) : w874281 O (c • y) = O.valuation c * w874281 O y := by
  have hmono : Monotone fun x : O.ValueGroup => O.valuation c * x := fun _ _ h => by
    simp only
    gcongr
  simp only [w874281, Pi.smul_apply, smul_eq_mul, map_mul]
  exact (Finset.apply_sup_eq_sup_comp (fun x : O.ValueGroup => O.valuation c * x)
    (fun _ _ => hmono.map_max) (mul_zero _)).symm
theorem w602593 (O : ValuationSubring Ω) {y : ι → Ω} (hy : y ≠ 0) : ∃ j, y j ≠ 0 ∧ w874281 O y = O.valuation (y j) := by
  obtain ⟨i₀, hi₀⟩ : ∃ i, y i ≠ 0 := by
    by_contra h
    push Not at h
    exact hy (funext h)
  obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup Finset.univ ⟨i₀, Finset.mem_univ _⟩
    (fun i => O.valuation (y i))
  refine ⟨j, fun h0 => hi₀ ?_, hj⟩
  have hle : O.valuation (y i₀) ≤ O.valuation (y j) :=
    hj ▸ Finset.le_sup (f := fun i => O.valuation (y i)) (Finset.mem_univ i₀)
  rw [h0, map_zero] at hle
  exact (Valuation.zero_iff _).mp (le_antisymm hle zero_le)
theorem w988166 {Γ Γ' : Type*} [LinearOrderedCommGroupWithZero Γ]
    [LinearOrderedCommGroupWithZero Γ'] (v : Valuation K Γ) (w : Valuation K Γ')
    (w573381 : Function.Surjective v) (h : ∀ a b, v a ≤ v b ↔ w a ≤ w b) :
    ∃ f : Γ →*₀ Γ', StrictMono f ∧ ∀ a, f (v a) = w a := by
  choose s hs using w573381
  have hf : ∀ a, w (s (v a)) = w a := fun a =>
    le_antisymm ((h _ _).1 (hs (v a)).le) ((h _ _).1 (hs (v a)).ge)
  refine ⟨{ toFun := fun x => w (s x), map_zero' := ?_, map_one' := ?_, map_mul' := ?_ }, ?_, hf⟩
  · simpa using hf 0
  · simpa using hf 1
  · intro x y
    obtain ⟨a, rfl⟩ : ∃ a, v a = x := ⟨s x, hs x⟩
    obtain ⟨b, rfl⟩ : ∃ b, v b = y := ⟨s y, hs y⟩
    show w (s (v a * v b)) = w (s (v a)) * w (s (v b))
    rw [← map_mul, hf, hf, hf, map_mul]
  · intro x y hxy
    obtain ⟨a, rfl⟩ : ∃ a, v a = x := ⟨s x, hs x⟩
    obtain ⟨b, rfl⟩ : ∃ b, v b = y := ⟨s y, hs y⟩
    show w (s (v a)) < w (s (v b))
    rw [hf, hf]
    exact not_le.1 fun hle => not_le.2 hxy ((h b a).2 hle)

theorem w588531 (j : K →+* Ω) (O : ValuationSubring Ω) (a b : K) :
    (O.comap j).valuation a ≤ (O.comap j).valuation b ↔ O.valuation (j a) ≤ O.valuation (j b) := by
  rcases eq_or_ne b 0 with rfl | hb
  · simp
  · have w246939 : j b ≠ 0 := (map_ne_zero j).2 hb
    rw [← div_le_one₀ (((O.comap j).valuation.pos_iff).2 hb), ← div_le_one₀ ((O.valuation.pos_iff).2 w246939),
      ← map_div₀, ← map_div₀, ValuationSubring.valuation_le_one_iff, ValuationSubring.valuation_le_one_iff,
      ValuationSubring.mem_comap, map_div₀]

theorem w513030 (j : K →+* Ω) (O : ValuationSubring Ω) : ∃ f : (O.comap j).ValueGroup →*₀ O.ValueGroup, StrictMono f ∧
    ∀ a, f ((O.comap j).valuation a) = O.valuation (j a) :=
  w988166 _ (O.valuation.comap j) (O.comap j).valuation_surjective
    (w588531 j O)
theorem w415942 (j : K →+* Ω) (O : ValuationSubring Ω) (f : (O.comap j).ValueGroup →*₀ O.ValueGroup)
    (hf : StrictMono f) (w573381 : ∀ a, f ((O.comap j).valuation a) = O.valuation (j a)) {ν : Type} [Fintype ν] (a : ν → K) :
    f (w874281 (O.comap j) a) = w874281 O (j ∘ a) := by
  have hbot : f ⊥ = ⊥ := by
    have h0 : (⊥ : (O.comap j).ValueGroup) = 0 := le_antisymm bot_le zero_le
    have h1 : (⊥ : O.ValueGroup) = 0 := le_antisymm bot_le zero_le
    rw [h0, h1, map_zero]
  unfold w874281
  rw [Finset.apply_sup_eq_sup_comp f (fun x y => hf.monotone.map_sup x y) hbot]
  exact Finset.sup_congr rfl fun i _ => w573381 (a i)

theorem w017372 (j : K →+* Ω) (O : ValuationSubring Ω) (a : ι → K) (a' : σ → K) (p p' : ℕ) (g : K) :
    w874281 (O.comap j) a' ^ p' = w874281 (O.comap j) a ^ p * (O.comap j).valuation g ↔
      w874281 O (j ∘ a') ^ p' = w874281 O (j ∘ a) ^ p * O.valuation (j g) := by
  obtain ⟨f, hf, w573381⟩ := w513030 j O
  rw [← w415942 j O f hf w573381 a, ← w415942 j O f hf w573381 a', ← w573381 g, ← map_pow, ← map_pow, ← map_mul]
  exact hf.injective.eq_iff.symm
theorem w759121 (O : ValuationSubring Ω) (hO : Over k O) (c : ι → k) (t : ι → Ω) :
    O.valuation (∑ i, c i • t i) ≤ w874281 O t := by
  refine Valuation.map_sum_le _ fun i _ => ?_
  rw [Algebra.smul_def, map_mul]
  calc O.valuation (algebraMap k Ω (c i)) * O.valuation (t i) ≤ 1 * O.valuation (t i) :=
        mul_le_mul_left ((O.valuation_le_one_iff _).2 (hO (c i))) _
    _ = O.valuation (t i) := one_mul _
    _ ≤ w874281 O t := Finset.le_sup (f := fun i => O.valuation (t i)) (Finset.mem_univ i)

theorem w277910 (O : ValuationSubring Ω) (y : ι → Ω) : w874281 O y ≤ 1 ↔ ∀ i, y i ∈ O := by
  simp [w874281, Finset.sup_le_iff, ValuationSubring.valuation_le_one_iff]

theorem w142782 (O : ValuationSubring Ω) (y : ι → Ω) {d : ℕ} (hd : 0 < d) :
    max 1 (w874281 O fun i => y i ^ d) = max 1 (w874281 O y) ^ d := by
  have hmono : Monotone fun x : O.ValueGroup => x ^ d := fun a b h => pow_le_pow_left' h d
  have hsup : w874281 O (fun i => y i ^ d) = w874281 O y ^ d := by
    unfold w874281
    simp only [map_pow]
    exact (Finset.apply_sup_eq_sup_comp_of_linearOrder (fun x : O.ValueGroup => x ^ d) hmono
      (by simp [bot_eq_zero, zero_pow hd.ne'])).symm
  rw [hsup, hmono.map_max, one_pow]

theorem w802384 (j : K →+* Ω) (O : ValuationSubring Ω) (a : ι → K) (b : σ → K) :
    w874281 (O.comap j) a ≤ max 1 (w874281 (O.comap j) b) ↔ w874281 O (j ∘ a) ≤ max 1 (w874281 O (j ∘ b)) := by
  obtain ⟨f, hf, hfv⟩ := w513030 j O
  have key : ∀ {τ : Type} [Fintype τ] (y : τ → K), f (w874281 (O.comap j) y) = w874281 O (j ∘ y) := by
    intro τ _ y
    unfold w874281
    rw [Finset.apply_sup_eq_sup_comp_of_linearOrder f hf.monotone (by simp [bot_eq_zero])]
    simp [Function.comp_def, hfv]
  rw [← hf.le_iff_le, hf.monotone.map_max, map_one, key, key]

theorem w224649 {v : σ → Ω} {t : ι → Ω} (h : ∀ O : ValuationSubring Ω, Over k O → w874281 O v ≤ 1 →
    w874281 O t ≤ 1) (i : ι) : IsIntegral (Algebra.adjoin k (Set.range v)) (t i) := by
  refine (D.w466619 _ _).2 fun O hO => ?_
  have hk : Over k O := fun c => hO _ (Subalgebra.algebraMap_mem _ c)
  have w573381 : w874281 O v ≤ 1 := (w277910 O v).2 fun a => hO _ (Algebra.subset_adjoin ⟨a, rfl⟩)
  exact (w277910 O t).1 (h O hk w573381) i

theorem w388326 {m : ℕ} (v : Fin m → Ω) (h : v159054 k (Set.range v) = m) :
    AlgebraicIndependent k v := by
  rw [D.w911380] at h
  let f := Ideal.kerLiftAlg (aeval v : MvPolynomial (Fin m) k →ₐ[k] Ω)
  have hf : Function.Injective f := Ideal.kerLiftAlg_injective _
  let A := MvPolynomial (Fin m) k ⧸ RingHom.ker (aeval v : MvPolynomial (Fin m) k →ₐ[k] Ω)
  have : Nontrivial A := ⟨⟨0, 1, fun h0 => by simpa using congrArg f h0⟩⟩
  have : NoZeroDivisors A := hf.noZeroDivisors f (map_zero f) (map_mul f)
  have : FaithfulSMul k A := (faithfulSMul_iff_algebraMap_injective k A).2 (algebraMap k A).injective
  let x : Fin m → A := fun a => Ideal.Quotient.mk _ (X a)
  have : Algebra.IsAlgebraic (Algebra.adjoin k (Set.range x)) A := by
    refine ⟨fun a => ?_⟩
    have ha : a ∈ Algebra.adjoin k (Set.range x) := by
      obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
      rw [Algebra.adjoin_range_eq_range_aeval]
      refine ⟨p, ?_⟩
      have := MvPolynomial.aeval_unique (Ideal.Quotient.mkₐ k (RingHom.ker (aeval v : MvPolynomial (Fin m) k →ₐ[k] Ω)))
      exact (congrArg (fun g : MvPolynomial (Fin m) k →ₐ[k] A => g p) this).symm
    exact isAlgebraic_algebraMap (⟨a, ha⟩ : Algebra.adjoin k (Set.range x))
  have hb := Algebra.IsAlgebraic.isTranscendenceBasis_of_le_trdeg_of_finite k x
    (by rw [show Algebra.trdeg k A = m from h]; simp)
  have w573381 : f ∘ x = v := by
    funext a
    simp [f, x]
  rw [← w573381]
  exact hb.1.map' hf

theorem w217966 {m : ℕ} {v : Fin m → Ω} {t : ι → Ω}
    (w573381 : ∀ a, v a ∈ adjoin k (Set.range t)) (ht : ∀ i, IsIntegral (Algebra.adjoin k (Set.range v)) (t i)) :
    v159054 k (Set.range v) = v159054 k (Set.range t) ∧ 0 < (adjoin k (Set.range v)).relfinrank (adjoin k (Set.range t)) := by
  have hle : adjoin k (Set.range v) ≤ adjoin k (Set.range t) := adjoin_le_iff.2 (Set.range_subset_iff.2 w573381)
  have hsub : Algebra.adjoin k (Set.range v) ≤ (adjoin k (Set.range v)).toSubalgebra :=
    algebra_adjoin_le_adjoin k _
  let : Algebra (Algebra.adjoin k (Set.range v)) (adjoin k (Set.range v)) :=
    (Subalgebra.inclusion hsub).toRingHom.toAlgebra
  have : IsScalarTower (Algebra.adjoin k (Set.range v)) (adjoin k (Set.range v)) Ω :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hint : ∀ i, IsIntegral (adjoin k (Set.range v)) (t i) := fun i => (ht i).tower_top
  refine ⟨le_antisymm (w913263 ?_) (w913263 ?_), ?_⟩
  · rintro _ ⟨a, rfl⟩
    exact w471765.2 (isAlgebraic_algebraMap (⟨v a, w573381 a⟩ : adjoin k (Set.range t)))
  · rintro _ ⟨i, rfl⟩
    exact w471765.2 (hint i).isAlgebraic
  · rw [relfinrank_eq_finrank_of_le hle, extendScalars_adjoin hle]
    have : FiniteDimensional (adjoin k (Set.range v)) (adjoin (adjoin k (Set.range v)) (Set.range t)) :=
      finiteDimensional_adjoin (by rintro _ ⟨i, rfl⟩; exact hint i)
    exact Module.finrank_pos

theorem w214712 [Infinite k] (t t' : ι → Ω) (h : w001567 k t' = w001567 k t) (ht : ∀ i, t' i ∈ adjoin k (Set.range t)) {d M : ℕ}
    (hd : 0 < d) (hM : v159054 k (Set.range t) = M)
    (w573381 : ∀ O : ValuationSubring Ω, Over k O → max 1 (w874281 O t') = max 1 (w874281 O t) ^ d) :
    (adjoin k (Set.range t')).relfinrank (adjoin k (Set.range t)) = d ^ M := by
  classical
  set E := adjoin k (Set.range t) with hE
  have w646646 : v159054 (⊥ : IntermediateField k Ω) (Set.range t) = M := by
    have h0 : v159054 k (∅ : Set Ω) = 0 := by
      unfold v159054
      rw [adjoin_empty]
      exact trdeg_eq_zero
    have := w654514 (k := k) (∅ : Set Ω) (Set.range t)
    rwa [Set.empty_union, h0, zero_add, adjoin_empty, hM, eq_comm] at this
  obtain ⟨u, w011583, w307513⟩ := D.w721912 ⊥ t w646646
  have hu : ∀ O : ValuationSubring Ω, Over k O → w874281 O t ≤ max 1 (w874281 O u) := fun O hO =>
    w307513 O fun c => by
      obtain ⟨x, hx⟩ := IntermediateField.mem_bot.1 c.2
      change (c : Ω) ∈ O
      rw [← hx]
      exact hO x
  choose c hc using fun a => (Submodule.mem_span_range_iff_exists_fun k).1 (w011583 a)
  let u' : Fin M → Ω := fun a => ∑ i, c a i • t' i
  obtain ⟨K₀, _, _, x₀, j, j', hj, hj'⟩ := v927822 h.symm
  let u₀ : Fin M → K₀ := fun a => ∑ i, c a i • x₀ i
  have w844594 : ⇑j ∘ u₀ = u := by
    funext a
    simp only [Function.comp_apply, u₀, map_sum, map_smul, ← hc a]
    exact Finset.sum_congr rfl fun i _ => by rw [← hj, Function.comp_apply]
  have w842723 : ⇑j' ∘ u₀ = u' := by
    funext a
    simp only [Function.comp_apply, u₀, u', map_sum, map_smul]
    exact Finset.sum_congr rfl fun i _ => by rw [← hj', Function.comp_apply]
  have hu' : ∀ O : ValuationSubring Ω, Over k O → w874281 O t' ≤ max 1 (w874281 O u') := by
    intro O hO
    let : Algebra K₀ Ω := j.toRingHom.toAlgebra
    obtain ⟨O₁, w465270, -⟩ := w776436 (O.comap j'.toRingHom) (Empty.elim : Empty → Ω)
      algebraicIndependent_empty_type
    have hk : Over k O₁ := fun c => by
      have hc₀ : algebraMap k K₀ c ∈ O.comap j'.toRingHom := by
        change j' (algebraMap k K₀ c) ∈ O
        rw [AlgHom.commutes]
        exact hO c
      rw [← w465270] at hc₀
      change j (algebraMap k K₀ c) ∈ O₁ at hc₀
      rwa [AlgHom.commutes] at hc₀
    have h1 := hu O₁ hk
    rw [← hj, ← w844594] at h1
    have h2 := (w802384 (algebraMap K₀ Ω) O₁ x₀ u₀).2 h1
    rw [w465270] at h2
    rw [← hj', ← w842723]
    exact (w802384 j'.toRingHom O x₀ u₀).1 h2
  have w586179 : ∀ i, t i ∈ E := fun i => subset_adjoin k _ ⟨i, rfl⟩
  have w281942 : ∀ a, u a ∈ E := fun a => hc a ▸ sum_mem fun i _ => E.toSubalgebra.smul_mem (w586179 i) _
  have hut : ∀ O : ValuationSubring Ω, Over k O → w874281 O u ≤ 1 → w874281 O t ≤ 1 := fun O hO h1 =>
    (hu O hO).trans (max_le le_rfl h1)
  obtain ⟨w805396, w508700⟩ := w217966 w281942 (w224649 hut)
  have hui : AlgebraicIndependent k u := w388326 u (w805396.trans hM)
  let w : Fin M → Ω := fun a => u a ^ d
  have w105981 : ∀ a, w a ∈ E := fun a => pow_mem (w281942 a) d
  have hwt : ∀ O : ValuationSubring Ω, Over k O → w874281 O w ≤ 1 → w874281 O t ≤ 1 := fun O hO h1 => by
    refine hut O hO ((w277910 O u).2 fun a => ?_)
    have h2 := (w277910 O w).1 h1 a
    rw [← O.valuation_le_one_iff] at h2 ⊢
    simp only [w, map_pow] at h2
    exact (pow_le_one_iff hd.ne').1 h2
  obtain ⟨w887975, w266015⟩ := w217966 w105981 (w224649 hwt)
  have hwi : AlgebraicIndependent k w := w388326 w (w887975.trans hM)
  have w853539 : ∀ a, u' a ∈ E := fun a => sum_mem fun i _ => E.toSubalgebra.smul_mem (ht i) _
  have w883112 : ∀ O : ValuationSubring Ω, Over k O → w874281 O u' ≤ 1 → w874281 O t ≤ 1 := fun O hO h1 => by
    have h2 : max 1 (w874281 O t) ^ d ≤ 1 := by
      rw [← w573381 O hO]
      exact max_le le_rfl ((hu' O hO).trans (max_le le_rfl h1))
    exact (le_max_right _ _).trans ((pow_le_one_iff hd.ne').1 h2)
  obtain ⟨w952759, w224732⟩ := w217966 w853539 (w224649 w883112)
  have w641409 : AlgebraicIndependent k u' := w388326 u' (w952759.trans hM)
  have w135890 : ∀ O : ValuationSubring Ω, Over k O → w874281 O u ≤ w874281 O t := fun O hO =>
    Finset.sup_le fun a _ => hc a ▸ w759121 O hO (c a) t
  have w724289 : ∀ O : ValuationSubring Ω, Over k O → w874281 O u' ≤ w874281 O t' := fun O hO =>
    Finset.sup_le fun a _ => w759121 O hO (c a) t'
  have hmono : ∀ O : ValuationSubring Ω, Monotone fun x : O.ValueGroup => x ^ d :=
    fun O a b hab => pow_le_pow_left' hab d
  have h1 := D.w242273 w u' hwi E w105981 w853539 w266015 fun O hO => calc
      w874281 O u' ≤ max 1 (w874281 O t') := (w724289 O hO).trans (le_max_right _ _)
      _ = max 1 (w874281 O t) ^ d := w573381 O hO
      _ ≤ max 1 (w874281 O u) ^ d := hmono O (max_le (le_max_left _ _) (hu O hO))
      _ = max 1 (w874281 O w) := (w142782 O u hd).symm
  have h2 := D.w242273 u' w w641409 E w853539 w105981 w224732 fun O hO => calc
      w874281 O w ≤ max 1 (w874281 O w) := le_max_right _ _
      _ = max 1 (w874281 O u) ^ d := w142782 O u hd
      _ ≤ max 1 (w874281 O t) ^ d := hmono O (max_le_max le_rfl (w135890 O hO))
      _ = max 1 (w874281 O t') := (w573381 O hO).symm
      _ ≤ max 1 (w874281 O u') := max_le (le_max_left _ _) (hu' O hO)
  have hwu : adjoin k (Set.range w) ≤ adjoin k (Set.range u) :=
    adjoin_le_iff.2 (Set.range_subset_iff.2 fun a => pow_mem (subset_adjoin k (Set.range u) ⟨a, rfl⟩) d)
  have w797304 : adjoin k (Set.range u) ≤ E := adjoin_le_iff.2 (Set.range_subset_iff.2 w281942)
  have w425458 : adjoin k (Set.range u') ≤ adjoin k (Set.range t') :=
    adjoin_le_iff.2 (Set.range_subset_iff.2 fun a => sum_mem fun i _ =>
      (adjoin k (Set.range t')).toSubalgebra.smul_mem (subset_adjoin k (Set.range t') ⟨i, rfl⟩) _)
  have w244890 : adjoin k (Set.range t') ≤ E := adjoin_le_iff.2 (Set.range_subset_iff.2 ht)
  have w841834 := relfinrank_mul_relfinrank hwu w797304
  have w534697 := relfinrank_mul_relfinrank w425458 w244890
  have hiso : (adjoin k (Set.range u')).relfinrank (adjoin k (Set.range t')) =
      (adjoin k (Set.range u)).relfinrank E := by
    have e1 := relfinrank_map_map (adjoin k (Set.range u₀)) (adjoin k (Set.range x₀)) j
    have e2 := relfinrank_map_map (adjoin k (Set.range u₀)) (adjoin k (Set.range x₀)) j'
    simp only [adjoin_map, ← Set.range_comp, hj, w844594, hj', w842723] at e1 e2
    rw [e1, e2]
  rw [D.w724197 u hui hd] at w841834
  rw [hiso] at w534697
  apply Nat.eq_of_mul_eq_mul_left w508700
  rw [w534697, ← le_antisymm h2 h1, ← w841834, mul_comm]
end val

theorem w820311 [Algebra Ω K] [IsScalarTower k Ω K] {t : Fin 2 → K} (ht : AlgebraicIndependent Ω t) (y : σ → Ω) (q : τ → Ω) :
    w001567 k (Sum.elim (t 0 • (algebraMap Ω K ∘ y)) (t 1 • (algebraMap Ω K ∘ q))) = w476351 k y q := by
  ext P
  let φ : MvPolynomial (Fin 2) Ω →ₐ[k] K := (MvPolynomial.aeval t).restrictScalars k
  have hφ : ∀ x, φ x = MvPolynomial.aeval t x := fun _ => rfl
  have hcomp : aeval (Sum.elim (t 0 • (algebraMap Ω K ∘ y)) (t 1 • (algebraMap Ω K ∘ q))) P =
      φ (aeval (Sum.elim (fun i => C (y i) * X 0) (fun j => C (q j) * X 1)) P) := by
    rw [MvPolynomial.comp_aeval_apply]
    refine congrArg (fun g => aeval g P) (funext fun s => ?_)
    rcases s with i | j
    · simp [hφ, mul_comm]
    · simp [hφ, mul_comm]
  simp only [w001567, w476351, RingHom.mem_ker, hcomp, hφ]
  exact map_eq_zero_iff _ ht
theorem w382984 (y : σ → Ω) (q : τ → Ω) {a b : Ω} (ha : a ≠ 0) (hb : b ≠ 0) : w476351 k (a • y) (b • q) = w476351 k y q := by
  set c : Fin 2 → Ω := ![a, b] with hc
  have hc0 : ∀ i, c i ≠ 0 := fun i => by fin_cases i <;> simp [hc, ha, hb]
  let ψ : MvPolynomial (Fin 2) Ω →ₐ[Ω] MvPolynomial (Fin 2) Ω := aeval fun i => C (c i) * X i
  let ψ' : MvPolynomial (Fin 2) Ω →ₐ[Ω] MvPolynomial (Fin 2) Ω := aeval fun i => C (c i)⁻¹ * X i
  have hinv : ψ'.comp ψ = AlgHom.id Ω _ := by
    apply MvPolynomial.algHom_ext
    intro i
    simp only [ψ, ψ', AlgHom.comp_apply, aeval_X, map_mul, aeval_C, MvPolynomial.algebraMap_eq, AlgHom.id_apply]
    rw [← mul_assoc, ← C_mul, mul_inv_cancel₀ (hc0 i), C_1, one_mul]
  have hinj : Function.Injective ψ := by
    intro P P' h
    have := congrArg ψ' h
    simpa [← AlgHom.comp_apply, hinv] using this
  have hcomp : ∀ P : MvPolynomial (σ ⊕ τ) k,
      aeval (Sum.elim (fun i => C ((a • y) i) * X 0) (fun j => C ((b • q) j) * X 1)) P =
        ψ (aeval (Sum.elim (fun i => C (y i) * X 0) (fun j => C (q j) * X 1)) P) := by
    intro P
    have : (aeval (Sum.elim (fun i => C ((a • y) i) * X 0) (fun j => C ((b • q) j) * X 1)) :
          MvPolynomial (σ ⊕ τ) k →ₐ[k] MvPolynomial (Fin 2) Ω) =
        (ψ.restrictScalars k).comp (aeval (Sum.elim (fun i => C (y i) * X 0) (fun j => C (q j) * X 1))) := by
      apply MvPolynomial.algHom_ext
      rintro (i | j) <;>
        simp [ψ, hc, Pi.smul_apply, smul_eq_mul, C_mul, mul_comm, mul_left_comm]
    exact congrArg (fun f => f P) this
  ext P
  simp only [w476351, RingHom.mem_ker, hcomp]
  exact map_eq_zero_iff ψ hinj
theorem w421772 (j : Ω →ₐ[k] K) (y : σ → Ω) (q : τ → Ω) (P : MvPolynomial (σ ⊕ τ) k) :
    aeval (Sum.elim (fun i => MvPolynomial.C ((j ∘ y) i) * X 0) (fun l => MvPolynomial.C ((j ∘ q) l) * X 1) :
        σ ⊕ τ → MvPolynomial (Fin 2) K) P =
      MvPolynomial.map (j : Ω →+* K)
        (aeval (Sum.elim (fun i => MvPolynomial.C (y i) * X 0) (fun l => MvPolynomial.C (q l) * X 1) :
          σ ⊕ τ → MvPolynomial (Fin 2) Ω) P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p p' hp hp' => rw [map_add, map_add, hp, hp', map_add]
  | mul_X p i hp =>
    rw [map_mul, map_mul, hp, map_mul, aeval_X, aeval_X]
    cases i <;> simp

theorem w921021 (j : Ω →ₐ[k] K) (y : σ → Ω) (q : τ → Ω) : w476351 k (j ∘ y) (j ∘ q) = w476351 k y q := by
  ext P
  simp only [w476351, RingHom.mem_ker]
  rw [w421772 j y q P]
  exact map_eq_zero_iff _ (MvPolynomial.map_injective _ (j : Ω →+* K).injective)
theorem w298685 {L υ : Type} [Field L] [Algebra k L] [Algebra Ω L]
    [IsScalarTower k Ω L] {u : υ → L} (hu : AlgebraicIndependent Ω u) (E : IntermediateField k L)
    (hE : E.toSubalgebra ≤ (IsScalarTower.toAlgHom k Ω L).range) : AlgebraicIndependent E u := by
  let e := AlgEquiv.ofInjective (IsScalarTower.toAlgHom k Ω L) (algebraMap Ω L).injective
  let ψ : E →+* Ω := e.symm.toRingHom.comp (Subalgebra.inclusion hE).toRingHom
  let _ : Algebra E Ω := ψ.toAlgebra
  have _ : IsScalarTower E Ω L := IsScalarTower.of_algebraMap_eq fun x => by
    have h : (e (e.symm (Subalgebra.inclusion hE x)) : L) =
        algebraMap Ω L (e.symm (Subalgebra.inclusion hE x)) := AlgEquiv.ofInjective_apply _ _ _
    rw [AlgEquiv.apply_symm_apply] at h
    exact h
  exact hu.restrictScalars ψ.injective

theorem w949184 {F L υ : Type} [Field F] [Field L] [Algebra F L] {u : υ → L}
    (hu : AlgebraicIndependent F u) : v159054 F (Set.range u) = Cardinal.mk υ := by
  rw [D.w911380, show w001567 F u = ⊥ from (RingHom.injective_iff_ker_eq_bot _).mp hu,
    (AlgEquiv.quotientBot F (MvPolynomial υ F)).trdeg_eq, MvPolynomial.trdeg_of_isDomain,
    Cardinal.lift_id]

theorem w037614 {y : σ → Ω} {q : τ → Ω} {i₀ : σ} {j₀ : τ} (hy : y i₀ = 1)
    (hq : q j₀ = 1) :
    Algebra.trdeg k (MvPolynomial (σ ⊕ τ) k ⧸ w476351 k y q) = v159054 k (v343061 y ∪ v343061 q) + 2 := by
  obtain ⟨L, _, _, _, _, _, t, ht⟩ := w599980 k Ω
  rw [← w820311 ht y q, ← D.w911380]
  set f := IsScalarTower.toAlgHom k Ω L with hf
  set z := Sum.elim (t 0 • (algebraMap Ω L ∘ y)) (t 1 • (algebraMap Ω L ∘ q)) with hz
  set A := f '' (v343061 y ∪ v343061 q) with hA
  have h0 : t 0 ≠ 0 := ht.ne_zero 0
  have h1 : t 1 ≠ 0 := ht.ne_zero 1
  have hgen : adjoin k (Set.range z) = adjoin k (A ∪ Set.range t) := by
    apply le_antisymm
    · rw [adjoin_le_iff]
      rintro _ ⟨i | j, rfl⟩
      · have hA' : f (y i) ∈ A := ⟨y i, Or.inl ⟨i, i₀, by rw [hy, div_one]⟩, rfl⟩
        simp only [z, Sum.elim_inl, Pi.smul_apply, Function.comp_apply, smul_eq_mul]
        exact mul_mem (subset_adjoin _ _ (Or.inr ⟨0, rfl⟩)) (subset_adjoin _ _ (Or.inl hA'))
      · have hA' : f (q j) ∈ A := ⟨q j, Or.inr ⟨j, j₀, by rw [hq, div_one]⟩, rfl⟩
        simp only [z, Sum.elim_inr, Pi.smul_apply, Function.comp_apply, smul_eq_mul]
        exact mul_mem (subset_adjoin _ _ (Or.inr ⟨1, rfl⟩)) (subset_adjoin _ _ (Or.inl hA'))
    · rw [adjoin_le_iff]
      rintro _ (⟨a, ⟨i, j, rfl⟩ | ⟨i, j, rfl⟩, rfl⟩ | ⟨m, rfl⟩)
      · have he : f (y i / y j) = z (Sum.inl i) / z (Sum.inl j) := by
          simp [z, f, mul_div_mul_left _ _ h0]
        rw [he]
        exact div_mem (subset_adjoin _ _ ⟨_, rfl⟩) (subset_adjoin _ _ ⟨_, rfl⟩)
      · have he : f (q i / q j) = z (Sum.inr i) / z (Sum.inr j) := by
          simp [z, f, mul_div_mul_left _ _ h1]
        rw [he]
        exact div_mem (subset_adjoin _ _ ⟨_, rfl⟩) (subset_adjoin _ _ ⟨_, rfl⟩)
      · fin_cases m
        · exact subset_adjoin _ _ ⟨Sum.inl i₀, by simp [z, hy]⟩
        · exact subset_adjoin _ _ ⟨Sum.inr j₀, by simp [z, hq]⟩
  have hE : (adjoin k A).toSubalgebra ≤ f.range := by
    rw [← AlgHom.fieldRange_toSubalgebra, toSubalgebra_le_toSubalgebra, adjoin_le_iff]
    rintro _ ⟨a, -, rfl⟩
    exact ⟨a, rfl⟩
  calc v159054 k (Set.range z) = v159054 k (A ∪ Set.range t) := by rw [v159054, v159054, hgen]
    _ = v159054 k A + v159054 (adjoin k A) (Set.range t) := w654514 _ _
    _ = v159054 k (v343061 y ∪ v343061 q) + 2 := by
      rw [hA, w099437, w949184 (w298685                             ht _ hE)]
      simp

theorem w901255 {y : σ → Ω} {q : τ → Ω} (hy : y ≠ 0) (hq : q ≠ 0) :
    Algebra.trdeg k (MvPolynomial (σ ⊕ τ) k ⧸ w476351 k y q) = v159054 k (v343061 y ∪ v343061 q) + 2 := by
  obtain ⟨i₀, hi⟩ := Function.ne_iff.mp hy
  obtain ⟨j₀, hj⟩ := Function.ne_iff.mp hq
  have hi' : y i₀ ≠ 0 := hi
  have hj' : q j₀ ≠ 0 := hj
  have ha : (y i₀)⁻¹ ≠ 0 := inv_ne_zero hi'
  have hb : (q j₀)⁻¹ ≠ 0 := inv_ne_zero hj'
  rw [← w382984 y q ha hb, ← w949402 y ha, ← w949402 q hb]
  exact w037614 (i₀ := i₀) (j₀ := j₀) (by simp [inv_mul_cancel₀ hi'])
    (by simp [inv_mul_cancel₀ hj'])

def w828026 (S : w911996 k) (y : S.ι → Ω) : Prop := ∀ (m : ℕ) (P : S.R), P.IsHomogeneous m → (P ∈ S.I ↔ aeval y P = 0)
theorem w602921 (y : σ → Ω) (q : τ → Ω) :
    (w476351 k y q).comap (rename Sum.swap) = w476351 k q y := by
  set e : MvPolynomial (Fin 2) Ω →ₐ[k] MvPolynomial (Fin 2) Ω :=
    (rename (Equiv.swap (0 : Fin 2) 1)).restrictScalars k with he
  have hinj : Function.Injective e := rename_injective _ (Equiv.injective _)
  ext P
  simp only [Ideal.mem_comap, w476351, RingHom.mem_ker]
  rw [aeval_rename]
  have hcomp : aeval ((Sum.elim (fun i => MvPolynomial.C (y i) * X 0)
      (fun j => MvPolynomial.C (q j) * X 1)) ∘ Sum.swap) P =
      e (aeval (Sum.elim (fun j => MvPolynomial.C (q j) * X 0)
        (fun i => MvPolynomial.C (y i) * X 1)) P) := by
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
    congr 2
    funext s
    rcases s with j | i <;> simp [he]
  rw [hcomp, map_eq_zero_iff _ hinj]

theorem w509478 (S : w911996 k) {y : S.ι → Ω} (hy : w828026 S y) (q : τ → Ω) : (w476351 k y q).comap (rename Sum.inl) = S.I := by
  rw [← w396999 S hy q, ← w602921 y q]
  ext P
  simp only [Ideal.mem_comap, rename_rename]
  rfl
theorem w892993 (S : w911996 k) {y : S.ι → Ω} (hy : w828026 S y) {z : S.ι → K} (h : w301972 k y z) : S.w662836 z := by
  intro P hP
  rw [w001567, RingHom.mem_ker]
  rw [← MvPolynomial.sum_homogeneousComponent P, map_sum]
  refine Finset.sum_eq_zero fun m _ => ?_
  have hm : homogeneousComponent m P ∈ S.I := S.hom P hP m
  exact h m _ (homogeneousComponent_isHomogeneous m P) ((hy m _ (homogeneousComponent_isHomogeneous m P)).1 hm)
theorem w323613 {P : MvPolynomial σ k} {d : ℕ} (hP : P.IsHomogeneous d) (c : Ω) (y : σ → Ω) :
    aeval (c • y) P = c ^ d * aeval y P := by
  simp only [aeval_def, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hm' : ∑ i ∈ m.support, m i = d := by
    have h := hP (mem_support_iff.mp hm)
    simpa [Finsupp.weight_apply, Finsupp.sum] using h
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hm']
  ring

theorem v501751 (S : w911996 k) (c : Ω) (y : S.ι → Ω) : S.v987712 (c • y) = c ^ S.d • S.v987712 y := by
  funext i
  simp only [w593071.v987712, Pi.smul_apply, smul_eq_mul]
  exact w323613 (S.w169362 i) c y
theorem w169061 (S : w911996 k) (j : Ω →ₐ[k] K) (y : S.ι → Ω) : S.v987712 (j ∘ y) = j ∘ S.v987712 y := by
  funext i
  change aeval (fun s => j (y s)) (S.F i) = j (aeval y (S.F i))
  rw [← AlgHom.comp_apply, comp_aeval]
theorem w481371 {R L υ : Type} [CommRing R] [CommRing L] [Algebra R L] [Fintype υ]
    {P : MvPolynomial υ R} {m : ℕ} (hP : P.IsHomogeneous m) (c : L) (y : υ → L) :
    aeval (c • y) P = c ^ m * aeval y P := by
  rw [aeval_def, aeval_def, eval₂_eq', eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun α hα => ?_
  have hw := hP (mem_support_iff.mp hα)
  have hs : ∑ i, α i = m := by
    rw [← hw]
    simp [Finsupp.weight_apply, Finsupp.sum_fintype]
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hs]
  ring

theorem w589445 (S : w911996 k) {y : S.ι → K} (hy : S.w662836 y) (c : K) : S.w662836 (c • y) := by
  intro P hP
  rw [w001567, RingHom.mem_ker, ← sum_homogeneousComponent P, map_sum]
  refine Finset.sum_eq_zero fun m _ => ?_
  rw [w481371 (homogeneousComponent_isHomogeneous m P),
    RingHom.mem_ker.mp (hy (S.hom P hP m)), mul_zero]

theorem w358306 [IsAlgClosed k] (S : w911996 k) {z : S.ι → Ω} (hz : S.w662836 z) (O : ValuationSubring Ω) (hO : Over k O) :
    w874281 O (S.v987712 z) = w874281 O z ^ S.d := by
  classical
  have w579870 : S.d ≠ 0 := by have := S.two_le; omega
  by_cases w333658 : z = 0
  · subst w333658
    have h0 : S.v987712 (0 : S.ι → Ω) = 0 := by simpa [zero_pow w579870] using v501751 S 0 (0 : S.ι → Ω)
    have w573381 : w874281 O (0 : S.ι → Ω) = 0 := by simpa using w339438 O 0 (0 : S.ι → Ω)
    rw [h0, w573381, zero_pow w579870]
  obtain ⟨j, hj0, hj⟩ := w602593 O w333658
  set z' : S.ι → Ω := (z j)⁻¹ • z with hz'
  have w490566 : ∀ i, z' i ∈ O := by
    intro i
    rw [← O.valuation_le_one_iff]
    have hle : O.valuation (z i) ≤ O.valuation (z j) := by
      rw [← hj]
      exact Finset.le_sup (f := fun i => O.valuation (z i)) (Finset.mem_univ i)
    have hpos : 0 < O.valuation (z j) := zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hj0)
    simp only [z', Pi.smul_apply, smul_eq_mul, map_mul, map_inv₀]
    rw [← div_eq_inv_mul]
    exact (div_le_one₀ hpos).mpr hle
  obtain ⟨K', iK, iA, ρ, -, w502670, w401770, -⟩ := w955610.D.v711957 (k := k) O hO
  have w135576 : ∀ i, S.v987712 z' i ∈ O := fun i => (w195125 hO ρ w502670 w490566 (S.F i)).1
  have h1 : w874281 O (S.v987712 z') = 1 := by
    refine le_antisymm (Finset.sup_le fun i _ => (O.valuation_le_one_iff _).mpr (w135576 i)) ?_
    by_contra hlt
    replace hlt := not_le.mp hlt
    let w965372 : S.ι → K' := fun i => ρ ⟨z' i, w490566 i⟩
    have happ : S.v987712 w965372 = 0 := by
      funext i
      obtain ⟨h, he⟩ := w195125 hO ρ w502670 w490566 (S.F i)
      change aeval w965372 (S.F i) = 0
      rw [← he, w401770]
      exact lt_of_le_of_lt (Finset.le_sup (f := fun i => O.valuation (S.v987712 z' i)) (Finset.mem_univ i)) hlt
    have hon : S.w662836 w965372 := by
      intro P hP
      obtain ⟨h, he⟩ := w195125 hO ρ w502670 w490566 P
      rw [w001567, RingHom.mem_ker, ← he]
      have h0 : (⟨aeval z' P, h⟩ : O) = 0 := Subtype.ext (RingHom.mem_ker.mp (w589445 S hz (z j)⁻¹ hP))
      rw [h0, map_zero]
    have hzb : w965372 j = 1 := by
      have w860464 : (⟨z' j, w490566 j⟩ : O) = 1 := Subtype.ext (by simp [z', inv_mul_cancel₀ hj0])
      simp only [w965372, w860464, map_one]
    have hinj : Function.Injective fun c : k => algebraMap k K' c • w965372 := by
      intro c c' h
      have := congrFun h j
      simpa [hzb] using this
    refine (Set.infinite_range_of_injective hinj).mono ?_ (w593071.w467770 S.tow593071 1 (0 : S.ι → K'))
    rintro _ ⟨c, rfl⟩
    refine ⟨w589445 S hon _, ?_⟩
    rw [Function.iterate_one]
    change S.v987712 (algebraMap k K' c • w965372) = 0
    rw [v501751, happ, smul_zero]
  have w808970 : z = z j • z' := by
    funext i
    simp only [z', Pi.smul_apply, smul_eq_mul]
    rw [mul_inv_cancel_left₀ hj0]
  calc w874281 O (S.v987712 z) = w874281 O (S.v987712 (z j • z')) := by rw [← w808970]
    _ = O.valuation (z j) ^ S.d := by rw [v501751, w339438,              h1, mul_one, map_pow]
    _ = w874281 O z ^ S.d := by rw [hj]

section pair
variable [IsAlgClosed k] [CharZero k] (S T : w911996 k) (hd : T.d = S.d)
include hd
omit hd in
theorem w161437 {F L : Type} [Field F] [Field L] [Algebra F L] {A B : IntermediateField F L}
    (h : A ≤ B) (E : IntermediateField F L) (hB : A.relfinrank B ≠ 0) :
    (A ⊔ E).relfinrank (B ⊔ E) ≤ A.relfinrank B := by
  have w120795 : A ≤ A ⊔ E := le_sup_left
  have w550553 : A ⊔ E ≤ B ⊔ E := sup_le_sup_right h E
  let _ : Algebra A (A ⊔ E : IntermediateField F L) := (inclusion w120795).toRingHom.toAlgebra
  have : IsScalarTower A (A ⊔ E : IntermediateField F L) L := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : FiniteDimensional A (extendScalars h) := by
    rw [relfinrank_eq_finrank_of_le h] at hB
    exact Module.finite_of_finrank_pos (Nat.pos_of_ne_zero hB)
  have key := adjoin_rank_le_of_isAlgebraic_right (A ⊔ E : IntermediateField F L) (extendScalars h)
  have hadj : adjoin (A ⊔ E : IntermediateField F L) ((extendScalars h : IntermediateField A L) : Set L) =
      extendScalars w550553 := by
    apply restrictScalars_injective F
    rw [restrictScalars_adjoin_eq_sup, coe_extendScalars, adjoin_self, extendScalars_restrictScalars,
      sup_comm B E]
    exact le_antisymm (sup_le (sup_le (le_sup_of_le_right h) le_sup_left) le_sup_right)
      (sup_le (le_sup_of_le_left le_sup_right) le_sup_right)
  rw [hadj] at key
  rw [relfinrank_eq_finrank_of_le h, relfinrank_eq_finrank_of_le w550553]
  exact Cardinal.toNat_le_toNat key (Module.rank_lt_aleph0 _ _)

omit hd in
theorem w773324 {L α β : Type} [Field L] [Fintype α] [Fintype β] (O : ValuationSubring L)
    (a : α → L) (b : β → L) : w874281 O (Sum.elim a b) = max (w874281 O a) (w874281 O b) := by
  unfold w874281
  rw [← Finset.univ_disjSum_univ, Finset.sup_disjSum]
  rfl

omit hd in
theorem w939625 {F L α : Type} [Field F] [Field L] [Algebra F L] (E : IntermediateField F L) {x : α → L}
    (hx : ∀ i, x i ∈ E) (P : MvPolynomial α F) : aeval x P ∈ E := by
  have hP : aeval x P ∈ Algebra.adjoin F (Set.range x) := by
    rw [Algebra.adjoin_range_eq_range_aeval]
    exact ⟨P, rfl⟩
  exact (Algebra.adjoin_le (S := E.toSubalgebra) (by rintro _ ⟨i, rfl⟩; exact hx i)) hP

theorem w617698 {Y : S.ι → K} {Q : T.ι → K} (hY : S.v893965 Y) (hQ : T.w662836 Q) (h0 : Q ≠ 0)
    (hs : w001567 k (Sum.elim (S.v987712 Y) (T.v987712 Q)) = w001567 k (Sum.elim Y Q)) (hr : v343061 Q ⊆ adjoin k (v343061 Y ∪ v343061 (T.v987712 Q)))
    (hn : (S.n : Cardinal) + 1 ≤ v159054 k (Set.range (Sum.elim Y Q))) : v159054 k (Set.range (Sum.elim Y Q)) = S.n + 1 ∧
      (S.w397363 (S.v987712 Y) ⊔ T.w397363 (T.v987712 Q)).relfinrank (S.w397363 Y ⊔ T.w397363 (T.v987712 Q)) = S.d ^ S.n := by
  classical
  have w579870 : 0 < S.d := by have := S.two_le; omega
  have w224611 : S.w662836 Y := hY.ge
  obtain ⟨M, hM⟩ := w365420 (k := k) (Set.finite_range (Sum.elim Y Q))
  have w573381 : ∀ O : ValuationSubring K, Over k O →
      max 1 (w874281 O (Sum.elim (S.v987712 Y) (T.v987712 Q))) = max 1 (w874281 O (Sum.elim Y Q)) ^ S.d := by
    intro O hO
    rw [w773324, w773324, w358306 S w224611 O hO, w358306 T hQ O hO, hd]
    have hmono : Monotone (fun x : O.ValueGroup => x ^ S.d) := fun a b h => pow_le_pow_left' h _
    generalize w874281 O Y = a
    generalize w874281 O Q = b
    rw [show max 1 (max a b) ^ S.d = max (1 ^ S.d) (max a b ^ S.d) from hmono.map_max,
      show max a b ^ S.d = max (a ^ S.d) (b ^ S.d) from hmono.map_max, one_pow]
  have ht : ∀ i, Sum.elim (S.v987712 Y) (T.v987712 Q) i ∈ adjoin k (Set.range (Sum.elim Y Q)) := by
    rintro (i | i)
    · exact w939625 _ (fun l => subset_adjoin k (Set.range (Sum.elim Y Q)) ⟨Sum.inl l, rfl⟩) _
    · exact w939625 _ (fun l => subset_adjoin k (Set.range (Sum.elim Y Q)) ⟨Sum.inr l, rfl⟩) _
  have w795580 := w214712 (Sum.elim Y Q) (Sum.elim (S.v987712 Y) (T.v987712 Q)) hs ht w579870 hM w573381
  rw [Set.Sum.elim_range, adjoin_union] at w795580
  set A := S.w397363 (S.v987712 Y) ⊔ T.w397363 (T.v987712 Q)
  set E := S.w397363 Y ⊔ T.w397363 (T.v987712 Q)
  set C := adjoin k (Set.range (Sum.elim Y Q))
  have w727232 : S.w397363 (S.v987712 Y) ≤ S.w397363 Y :=
    adjoin_le_iff.mpr (by rintro _ ⟨i, rfl⟩; exact w939625 _ (fun l => subset_adjoin k (Set.range Y) ⟨l, rfl⟩) _)
  have w120795 : A ≤ E := sup_le_sup_right w727232 _
  have w355375 : E ≤ C := by
    refine sup_le (adjoin_le_iff.mpr ?_) (adjoin_le_iff.mpr ?_)
    · rintro _ ⟨i, rfl⟩
      exact subset_adjoin k _ ⟨Sum.inl i, rfl⟩
    · rintro _ ⟨i, rfl⟩
      exact w939625 _ (fun l => subset_adjoin k (Set.range (Sum.elim Y Q)) ⟨Sum.inr l, rfl⟩) _
  have hmul := relfinrank_mul_relfinrank w120795 w355375
  change A.relfinrank C = S.d ^ M at w795580
  have happ := S.w781681 hY
  have hb : A.relfinrank E ≤ S.d ^ S.n :=
    (w161437 w727232 _ (by rw [happ]; positivity)).trans_eq happ
  obtain ⟨j, hj⟩ : ∃ j, Q j ≠ 0 := by
    by_contra hc
    push Not at hc
    exact h0 (funext hc)
  obtain ⟨i, hi⟩ : ∃ i, T.v987712 Q i ≠ 0 := by
    by_contra hc
    push Not at hc
    have hX : (X (Sum.inr j) : MvPolynomial (S.ι ⊕ T.ι) k) ∈ w001567 k (Sum.elim (S.v987712 Y) (T.v987712 Q)) := by
      simp [w001567, RingHom.mem_ker, hc]
    rw [hs] at hX
    exact hj (by simpa [w001567, RingHom.mem_ker] using hX)
  have hsub : v343061 Y ∪ v343061 (T.v987712 Q) ⊆ (E : Set K) := by
    rintro _ (⟨a, b, rfl⟩ | ⟨a, b, rfl⟩)
    · exact div_mem (le_sup_left (b := T.w397363 (T.v987712 Q)) (subset_adjoin k _ ⟨a, rfl⟩))
        (le_sup_left (b := T.w397363 (T.v987712 Q)) (subset_adjoin k _ ⟨b, rfl⟩))
    · exact div_mem (le_sup_right (a := S.w397363 Y) (subset_adjoin k _ ⟨a, rfl⟩))
        (le_sup_right (a := S.w397363 Y) (subset_adjoin k _ ⟨b, rfl⟩))
  have w775088 : ∀ a ∈ v343061 Q, a ∈ E := fun a ha => adjoin_le_iff.mpr hsub (hr ha)
  have hu : ∀ l, ((Q j)⁻¹ • Q) l ∈ E := fun l => w775088 _ ⟨l, j, by simp [div_eq_mul_inv, mul_comm]⟩
  have w659561 : Q = Q j • ((Q j)⁻¹ • Q) := by rw [smul_smul, mul_inv_cancel₀ hj, one_smul]
  have w003324 : T.v987712 Q i = Q j ^ S.d * T.v987712 ((Q j)⁻¹ • Q) i := by
    conv_lhs => rw [w659561, v501751]
    rw [hd]
    rfl
  have w462571 : Q j ^ S.d ∈ E := by
    have w713276 : T.v987712 ((Q j)⁻¹ • Q) i ≠ 0 := fun h => hi (by rw [w003324, h, mul_zero])
    rw [show Q j ^ S.d = T.v987712 Q i / T.v987712 ((Q j)⁻¹ • Q) i by rw [w003324, mul_div_assoc, div_self w713276, mul_one]]
    exact div_mem (le_sup_right (a := S.w397363 Y) (subset_adjoin k _ ⟨i, rfl⟩)) (w939625 E hu _)
  have hint : IsIntegral E (Q j) :=
    ⟨Polynomial.X ^ S.d - Polynomial.C ⟨_, w462571⟩, Polynomial.monic_X_pow_sub_C _ w579870.ne', by simp⟩
  have := adjoin.finiteDimensional hint
  have w579527 : extendScalars w355375 ≤ E⟮Q j⟯ := by
    intro x hx
    change x ∈ (E⟮Q j⟯).restrictScalars k
    rw [restrictScalars_adjoin_eq_sup]
    refine (adjoin_le_iff.mpr ?_ : C ≤ E ⊔ adjoin k {Q j}) hx
    rintro _ ⟨l | l, rfl⟩
    · exact le_sup_left (b := adjoin k {Q j}) (le_sup_left (b := T.w397363 (T.v987712 Q)) (subset_adjoin k _ ⟨l, rfl⟩))
    · have hl : Q l = Q l / Q j * Q j := by field_simp
      change Q l ∈ E ⊔ adjoin k {Q j}
      rw [hl]
      exact mul_mem (le_sup_left (b := adjoin k {Q j}) (w775088 _ ⟨l, j, rfl⟩))
        (le_sup_right (a := E) (mem_adjoin_simple_self k (Q j)))
  have ha : E.relfinrank C ≤ S.d := by
    rw [relfinrank_eq_finrank_of_le w355375]
    refine (IntermediateField.finrank_le_of_le_right w579527).trans ?_
    rw [adjoin.finrank hint]
    refine (Polynomial.natDegree_le_natDegree (minpoly.degree_le_of_ne_zero E (Q j)
      (Polynomial.X_pow_sub_C_ne_zero w579870 (⟨_, w462571⟩ : E)) (by simp))).trans ?_
    rw [Polynomial.natDegree_X_pow_sub_C]
  rw [hM] at hn
  norm_cast at hn
  have hM' : M = S.n + 1 := by
    have hle : S.d ^ M ≤ S.d ^ (S.n + 1) := by
      rw [← w795580, ← hmul, pow_succ]
      exact Nat.mul_le_mul hb ha
    have := (Nat.pow_le_pow_iff_right S.two_le).mp hle
    omega
  refine ⟨by rw [hM, hM']; push_cast; rfl, le_antisymm hb ?_⟩
  have w112245 : S.d ^ S.n * S.d ≤ A.relfinrank E * S.d := by
    rw [← pow_succ, ← hM', ← w795580, ← hmul]
    exact Nat.mul_le_mul_left _ ha
  exact Nat.le_of_mul_le_mul_right w112245 w579870
omit hd in
omit [IsAlgClosed k] [CharZero k] in
theorem w126697 (Y : S.ι → K) : S.w397363 (S.v987712 Y) ≤ S.w397363 Y := by
  rw [w593071.w397363, adjoin_le_iff]
  rintro _ ⟨i, rfl⟩
  refine algebra_adjoin_le_adjoin k _ ?_
  rw [Algebra.adjoin_range_eq_range_aeval]
  exact ⟨S.F i, rfl⟩

omit hd [IsAlgClosed k] [CharZero k] in
theorem w509856 (φ : K →ₐ[k] K) {Y : S.ι → K} (hY : S.w662836 Y) : S.w662836 (φ ∘ Y) := by
  intro P hP
  have hP' : aeval Y P = 0 := hY hP
  change aeval (fun i => φ (Y i)) P = 0
  rw [← comp_aeval_apply, hP', map_zero]

omit hd [IsAlgClosed k] [CharZero k] in
theorem w695208 (φ : K →ₐ[k] K) (Y : S.ι → K) : S.v987712 (φ ∘ Y) = φ ∘ S.v987712 Y := by
  funext i
  exact (comp_aeval_apply Y φ (S.F i)).symm

omit hd in
theorem w015142 [IsAlgClosed K] {Y Y' : S.ι → K} (hY : S.w662836 Y) (E : IntermediateField k K)
    (h : (S.w397363 (S.v987712 Y) ⊔ E).relfinrank (S.w397363 Y ⊔ E) = S.d ^ S.n) (hY' : S.w662836 Y') (he : S.v987712 Y' = S.v987712 Y) :
    ∃ φ : K ≃ₐ[k] K, φ ∘ Y = Y' ∧ ∀ a ∈ E, φ a = a := by
  classical
  set L := S.w397363 (S.v987712 Y) ⊔ E with hL
  have hle : L ≤ S.w397363 Y ⊔ E := sup_le_sup_right (w126697 S Y) E
  have hadj : adjoin L (Set.range Y) = extendScalars hle := by
    apply restrictScalars_injective k
    rw [restrictScalars_adjoin_eq_sup, extendScalars_restrictScalars, hL]
    change S.w397363 (S.v987712 Y) ⊔ E ⊔ S.w397363 Y = S.w397363 Y ⊔ E
    rw [sup_right_comm, sup_eq_right.2 (w126697 S Y)]
  have hfin : Module.finrank L (adjoin L (Set.range Y)) = S.d ^ S.n := by
    rw [hadj, ← relfinrank_eq_finrank_of_le]
    exact h
  have hpos : 0 < S.d ^ S.n := pow_pos (by have := S.two_le; omega) _
  have : FiniteDimensional L (adjoin L (Set.range Y)) := FiniteDimensional.of_finrank_pos (hfin ▸ hpos)
  have hsep : ∀ i, IsSeparable L (Y i) := fun i => by
    have hi : IsIntegral L (Y i) :=
      (isIntegral_iff (x := (⟨Y i, subset_adjoin L _ ⟨i, rfl⟩⟩ : adjoin L (Set.range Y)))).1 (.of_finite L _)
    exact (minpoly.irreducible hi).separable
  have hcard := w955610.D.w770642 (k := L) Y hsep
  rw [hfin] at hcard
  have hsub : {y' | ∃ τ : K ≃ₐ[L] K, y' = τ ∘ Y} ⊆ {y | S.w662836 y ∧ S.v987712^[1] y = S.v987712 Y} := by
    rintro _ ⟨τ, rfl⟩
    refine ⟨w509856 S ((τ : K →ₐ[L] K).restrictScalars k) hY, ?_⟩
    rw [Function.iterate_one]
    refine (w695208 S ((τ : K →ₐ[L] K).restrictScalars k) Y).trans ?_
    funext i
    exact τ.commutes ⟨S.v987712 Y i, le_sup_left (b := E) (subset_adjoin k _ ⟨i, rfl⟩)⟩
  have heq := Set.eq_of_subset_of_ncard_le hsub
    (by rw [hcard]; simpa using S.w933537 1 (S.v987712 Y)) (S.w467770 1 (S.v987712 Y))
  obtain ⟨τ, hτ⟩ : Y' ∈ {y' | ∃ τ : K ≃ₐ[L] K, y' = τ ∘ Y} := heq ▸ ⟨hY', by simpa using he⟩
  exact ⟨τ.restrictScalars k, hτ.symm, fun a ha => τ.commutes ⟨a, le_sup_right (a := S.w397363 (S.v987712 Y)) ha⟩⟩
omit hd in
omit [IsAlgClosed k] [CharZero k] in
theorem w424696 [IsAlgClosed K] {O : ValuationSubring K} (ξ : O →+* Ω) {p : Polynomial O}
    (hp : p.Monic) {c : Ω} (hc : (p.map ξ).IsRoot c) : ∃ b, ξ b = c := by
  induction h : p.natDegree generalizing p with
  | zero =>
    obtain rfl := Polynomial.eq_one_of_monic_natDegree_zero hp h
    simp at hc
  | succ n ih =>
    have w795580 : (p.map (algebraMap O K)).natDegree = n + 1 := by
      rw [Polynomial.Monic.natDegree_map hp, h]
    obtain ⟨r, hr⟩ := IsAlgClosed.exists_root (p.map (algebraMap O K)) fun h0 => by
      rw [Polynomial.natDegree_eq_zero_iff_degree_le_zero.mpr h0.le] at w795580
      omega
    have w831384 : IsIntegral O r := ⟨p, hp, by rwa [Polynomial.IsRoot, Polynomial.eval_map] at hr⟩
    obtain ⟨r', rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp w831384
    have w432456 : p.IsRoot r' := by
      apply Subtype.val_injective
      rw [Polynomial.IsRoot, Polynomial.eval_map, Polynomial.eval₂_at_apply] at hr
      simpa using hr
    have hfac := Polynomial.mul_divByMonic_eq_iff_isRoot.mpr w432456
    have hm : (p /ₘ (Polynomial.X - Polynomial.C r')).Monic :=
      (Polynomial.monic_X_sub_C r').of_mul_monic_left (hfac.symm ▸ hp)
    have hn : (p /ₘ (Polynomial.X - Polynomial.C r')).natDegree = n := by
      have := congrArg Polynomial.natDegree hfac
      rw [(Polynomial.monic_X_sub_C r').natDegree_mul hm, Polynomial.natDegree_X_sub_C, h] at this
      omega
    rw [← hfac, Polynomial.IsRoot, Polynomial.map_mul, Polynomial.eval_mul, mul_eq_zero] at hc
    rcases hc with hc | hc
    · simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C, Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_C, sub_eq_zero] at hc
      exact ⟨r', hc.symm⟩
    · exact ih hm hc hn

omit [IsAlgClosed k] [CharZero k] [Algebra k K] hd in
theorem w037817 [IsAlgClosed K] {O : ValuationSubring K} (ξ : O →+* Ω)
    {A : Subalgebra k Ω} (hA : ∀ a ∈ A, a ∈ ξ.range) {c : Ω} (hc : IsIntegral A c) : c ∈ ξ.range := by
  obtain ⟨p, hp, hpc⟩ := hc
  have hl : p.map (algebraMap A Ω) ∈ Polynomial.lifts ξ := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro n
    rw [Polynomial.coeff_map]
    exact RingHom.mem_range.mp (hA _ (p.coeff n).2)
  obtain ⟨q, hq, -, hqm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hl (hp.map _)
  obtain ⟨b, hb⟩ := w424696 ξ hqm (c := c) (by
    rw [hq, Polynomial.IsRoot, Polynomial.eval_map]
    exact hpc)
  exact ⟨b, hb⟩

omit [IsAlgClosed k] [CharZero k] hd in
theorem w557993 {O : ValuationSubring K} {A : Subalgebra k K} (hA : ∀ a ∈ A, a ∈ O) {c : K}
    (hc : IsIntegral A c) : c ∈ O := by
  obtain ⟨p, hp, hpc⟩ := hc
  let f : A →+* O := (algebraMap A K).codRestrict O fun a => hA _ a.2
  have hint : IsIntegral O c := ⟨p.map f, hp.map f, by
    rw [Polynomial.eval₂_map]
    exact hpc⟩
  obtain ⟨b, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  exact b.2

omit hd in
theorem w162238 [IsAlgClosed K] [IsAlgClosed Ω] {Y : S.ι → K} {Q : T.ι → K} (hY : S.v893965 Y) (hQ : T.w662836 Q)
    (ht : ∀ Y', S.w662836 Y' → S.v987712 Y' = S.v987712 Y → ∃ φ : K ≃ₐ[k] K, φ ∘ Y = Y' ∧ φ ∘ T.v987712 Q = T.v987712 Q)
    {y : S.ι → Ω} {q : T.ι → Ω} (hy : S.w662836 y) (h : w001567 k (Sum.elim (S.v987712 Y) (T.v987712 Q)) ≤ w001567 k (Sum.elim (S.v987712 y) q)) :
    ∃ q', w001567 k (Sum.elim Y Q) ≤ w001567 k (Sum.elim y q') ∧ T.v987712 q' = q := by
  classical
  obtain ⟨O, hO, hx, ξ, w554500, w080462, w218222⟩ := v485645 (Ω := K) (K := Ω) h
  have w727232 : ∀ i, S.v987712 Y i ∈ O := fun i => hx (Sum.inl i)
  have w202065 : ∀ j, T.v987712 Q j ∈ O := fun j => hx (Sum.inr j)
  have w353765 : ∀ i, ξ ⟨_, w727232 i⟩ = S.v987712 y i := fun i => w080462 (Sum.inl i)
  have w597432 : ∀ j, ξ ⟨_, w202065 j⟩ = q j := fun j => w080462 (Sum.inr j)
  have hcong : ∀ a b : O, ξ a = ξ b → O.valuation ((a : K) - b) < 1 := fun a b hab =>
    (w218222 (a - b)).mp (by rw [map_sub, hab, sub_self])
  have w244077 : ∀ a b : O, O.valuation ((a : K) - b) < 1 → ξ a = ξ b := fun a b hab =>
    sub_eq_zero.mp (by rw [← map_sub]; exact (w218222 (a - b)).mpr hab)
  have hyr : ∀ i, y i ∈ ξ.range := fun i => by
    refine w037817 ξ (fun a ha => ?_) (S.w757424 hy i)
    refine Algebra.adjoin_le (S := { ξ.range with
      algebraMap_mem' := fun c => ⟨⟨_, hO c⟩, w554500 c⟩ }) ?_ ha
    rintro _ ⟨j, rfl⟩
    exact ⟨_, w353765 j⟩
  choose z hz using fun i => RingHom.mem_range.mp (hyr i)
  obtain ⟨Y', w713234, w779035, w012139⟩ := S.w808150 1 ((S.w906702 hY.ge).mpr hY) O hO (fun i => (z i : K))
    (fun i => (z i).2) (fun P hP => by
      obtain ⟨hm, he⟩ := w195125 hO ξ w554500 (fun i => (z i).2) P
      refine (w218222 ⟨_, hm⟩).mp ?_
      rw [he]
      simp only [Subtype.coe_eta, hz]
      exact RingHom.mem_ker.mp (hy hP))
    (fun i => by
      obtain ⟨hm, he⟩ := w195125 hO ξ w554500 (fun i => (z i).2) (S.F i)
      refine hcong ⟨_, hm⟩ ⟨_, w727232 i⟩ ?_
      rw [he, w353765]
      simp only [Subtype.coe_eta, hz]
      rfl)
  rw [Function.iterate_one] at w779035
  have w123177 : ∀ i, Y' i ∈ O := fun i => by
    have := O.add_mem _ _ (O.mem_of_valuation_le_one _ (w012139 i).le) (z i).2
    rwa [sub_add_cancel] at this
  have w064532 : ∀ i, ξ ⟨_, w123177 i⟩ = y i := fun i => by
    rw [← hz i]
    exact w244077 _ _ (w012139 i)
  obtain ⟨φ, w126268, w985744⟩ := ht Y' w713234 w779035
  have w451052 : T.w662836 (φ ∘ Q) := by
    intro P hP
    show aeval (fun j => (φ : K →ₐ[k] K) (Q j)) P = 0
    rw [← MvPolynomial.comp_aeval_apply, RingHom.mem_ker.mp (hQ hP), map_zero]
  have w324632 : T.v987712 (φ ∘ Q) = T.v987712 Q := by
    have := w169061 T (φ : K →ₐ[k] K) Q
    rw [AlgEquiv.coe_toAlgHom] at this
    rw [this, w985744]
  have w357979 : ∀ j, φ (Q j) ∈ O := fun j => by
    have hi := T.w757424 w451052 j
    rw [w324632] at hi
    refine w557993 (fun a ha => ?_) hi
    refine Algebra.adjoin_le (S := { O.toSubring with algebraMap_mem' := hO }) ?_ ha
    rintro _ ⟨j, rfl⟩
    exact w202065 j
  refine ⟨fun j => ξ ⟨_, w357979 j⟩, fun P hP => ?_, funext fun j => ?_⟩
  · have hx' : ∀ s, Sum.elim Y' (φ ∘ Q) s ∈ O := fun s => by
      cases s with
      | inl i => exact w123177 i
      | inr j => exact w357979 j
    obtain ⟨hm, he⟩ := w195125 hO ξ w554500 hx' P
    have w990265 : (fun s => ξ ⟨Sum.elim Y' (φ ∘ Q) s, hx' s⟩) = Sum.elim y fun j => ξ ⟨_, w357979 j⟩ := by
      funext s
      cases s with
      | inl i => exact w064532 i
      | inr j => rfl
    have h0 : aeval (Sum.elim Y' (φ ∘ Q)) P = 0 := by
      have e : Sum.elim Y' (φ ∘ Q) = fun s => (φ : K →ₐ[k] K) (Sum.elim Y Q s) := by
        rw [← w126268]
        funext s
        cases s <;> rfl
      rw [e, ← MvPolynomial.comp_aeval_apply, RingHom.mem_ker.mp hP, map_zero]
    show aeval _ P = 0
    rw [← w990265, ← he, show (⟨_, hm⟩ : O) = 0 from Subtype.ext h0, map_zero]
  · obtain ⟨hm, he⟩ := w195125 hO ξ w554500 (x := fun j => φ (Q j)) w357979 (T.F j)
    show aeval _ (T.F j) = q j
    rw [← he, ← w597432 j]
    exact congrArg ξ (Subtype.ext (congrFun w324632 j))
omit [IsAlgClosed k] [CharZero k] hd in
theorem w371326 [Algebra Ω K] {t : ι → K} (ht : AlgebraicIndependent Ω t) {n : ℕ}
    (hn : 0 < n) : AlgebraicIndependent Ω fun i => t i ^ n := by
  rw [algebraicIndependent_iff_injective_aeval] at ht ⊢
  have he : (aeval fun i => t i ^ n : MvPolynomial ι Ω →ₐ[Ω] K) = (aeval t).comp (expand n) := by
    ext i
    simp
  rw [he, AlgHom.coe_comp]
  exact ht.comp (expand_injective hn)
omit [IsAlgClosed k] [CharZero k] hd in
theorem w939371 {y : S.ι → Ω} {q : T.ι → Ω} {y' : S.ι → K} {q' : T.ι → K}
    (h : w001567 k (Sum.elim y q) = w001567 k (Sum.elim y' q')) :
    w001567 k (Sum.elim (S.v987712 y) (T.v987712 q)) = w001567 k (Sum.elim (S.v987712 y') (T.v987712 q')) := by
  have key : ∀ {M : Type} [Field M] [Algebra k M] (a : S.ι → M) (b : T.ι → M),
      w001567 k (Sum.elim (S.v987712 a) (T.v987712 b)) = (w001567 k (Sum.elim a b)).comap
        (bind₁ (Sum.elim (fun i => rename Sum.inl (S.F i)) (fun j => rename Sum.inr (T.F j)))) := by
    intro M _ _ a b
    ext P
    simp only [w001567, RingHom.mem_ker, Ideal.mem_comap, aeval_bind₁]
    congr! 2
    ext (i | j) <;> simp [w593071.v987712, aeval_rename]
  rw [key, key, h]
omit [IsAlgClosed k] [CharZero k] hd in
theorem w542376 (j : Ω →ₐ[k] K) (y : σ → Ω) (q : T.ι → Ω) :
    v343061 (j ∘ q) ⊆ adjoin k (v343061 (j ∘ y) ∪ v343061 (T.v987712 (j ∘ q))) ↔ v343061 q ⊆ adjoin k (v343061 y ∪ v343061 (T.v987712 q)) := by
  have hj : Function.Injective j := (j : Ω →+* K).injective
  rw [w564734, w564734, w169061, w564734, ← Set.image_union, ← IntermediateField.adjoin_map,
    IntermediateField.coe_map, Set.image_subset_image_iff hj]
theorem w261369 {y : S.ι → Ω} {q : T.ι → Ω} (hs : w476351 k (S.v987712 y) (T.v987712 q) = w476351 k y q)
    (hr : v343061 q ⊆ adjoin k (v343061 y ∪ v343061 (T.v987712 q))) {y' : S.ι → K} {q' : T.ι → K} (h : w001567 k (Sum.elim y' q') = w476351 k y q) :
    w001567 k (Sum.elim (S.v987712 y') (T.v987712 q')) = w476351 k y q ∧ v343061 q' ⊆ adjoin k (v343061 y' ∪ v343061 (T.v987712 q')) := by
  obtain ⟨L, _, _, _, _, _, t, ht⟩ := w599980 k Ω
  have hS : 0 < S.d := by have := S.two_le; omega
  have w713276 : ∀ i, t i ≠ 0 := ht.ne_zero
  have hx : w001567 k (Sum.elim (t 0 • (algebraMap Ω L ∘ y)) (t 1 • (algebraMap Ω L ∘ q))) = w476351 k y q := w820311 ht y q
  have w900423 : ∀ (c : L) (w : S.ι → Ω), S.v987712 (c • (algebraMap Ω L ∘ w)) = c ^ S.d • (algebraMap Ω L ∘ S.v987712 w) := by
    intro c w
    rw [v501751]
    exact congrArg _ (w169061 S (IsScalarTower.toAlgHom k Ω L) w)
  have w352852 : ∀ (c : L) (w : T.ι → Ω), T.v987712 (c • (algebraMap Ω L ∘ w)) = c ^ S.d • (algebraMap Ω L ∘ T.v987712 w) := by
    intro c w
    rw [v501751, hd]
    exact congrArg _ (w169061 T (IsScalarTower.toAlgHom k Ω L) w)
  have w462571 : w001567 k (Sum.elim (t 0 ^ S.d • (algebraMap Ω L ∘ S.v987712 y)) (t 1 ^ S.d • (algebraMap Ω L ∘ T.v987712 q))) =
      w476351 k (S.v987712 y) (T.v987712 q) := w820311 (w371326 ht hS) (S.v987712 y) (T.v987712 q)
  refine ⟨?_, ?_⟩
  · rw [← w939371 S T (hx.trans h.symm), w900423, w352852, w462571, hs]
  · obtain ⟨K₀, _, _, x₀, j, j', hj, hj'⟩ := v927822 (hx.trans h.symm)
    have hy' : y' = j' ∘ (x₀ ∘ Sum.inl) := by rw [← Function.comp_assoc, hj']; rfl
    have hq' : q' = j' ∘ (x₀ ∘ Sum.inr) := by rw [← Function.comp_assoc, hj']; rfl
    have hy₁ : j ∘ (x₀ ∘ Sum.inl) = t 0 • (algebraMap Ω L ∘ y) := by rw [← Function.comp_assoc, hj]; rfl
    have hq₁ : j ∘ (x₀ ∘ Sum.inr) = t 1 • (algebraMap Ω L ∘ q) := by rw [← Function.comp_assoc, hj]; rfl
    rw [hy', hq', w542376, ← w542376 T j, hy₁, hq₁, w352852, w949402 _ (w713276 0),
      w949402 _ (w713276 1), w949402 _ (pow_ne_zero _ (w713276 1))]
    have hr' := (w542376 T (IsScalarTower.toAlgHom k Ω L) y q).2 hr
    rw [w169061] at hr'
    exact hr'
end pair

end
end w955610.w288298
