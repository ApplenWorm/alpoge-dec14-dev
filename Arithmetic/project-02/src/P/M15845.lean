import P.M65371

noncomputable section

namespace w439130.w285463

open w705092

namespace w159766
open IntermediateField Polynomial

theorem w886453 {L : Type} [Field L] (W : ValuationSubring L) (y : W) (h : IsUnit y) :
    (y : L)⁻¹ ∈ W := by
  obtain ⟨z, hz⟩ := h.exists_right_inv
  have : (y : L) * z = 1 := by simpa using congrArg Subtype.val hz
  rw [inv_eq_of_mul_eq_one_right this]; exact z.2

theorem w056474 {L : Type} [Field L] (W : ValuationSubring L) (y : W)
    (h0 : (y : L) ≠ 0) (h : (y : L)⁻¹ ∈ W) : IsUnit y :=
  IsUnit.of_mul_eq_one (a := y) ⟨_, h⟩ (Subtype.ext (by simp [mul_inv_cancel₀ h0]))

theorem w065006 {k E : Type} [Field k] [IsAlgClosed k] [Field E]
    (A : ValuationSubring k) (τ : A →+* E) (hτ : Function.Surjective τ) : IsAlgClosed E := by
  refine IsAlgClosed.of_exists_root _ fun p w295639 hirr => ?_
  obtain ⟨q, hq, w795580, hqm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic
    ((Polynomial.lifts_iff_coeff_lifts _).2 fun n => hτ _) w295639
  have hp1 : p.natDegree ≠ 0 := fun h =>
    hirr.not_isUnit (by rw [w295639.natDegree_eq_zero.1 h]; exact isUnit_one)
  have hd : (q.map A.subtype).degree ≠ 0 := by
    rw [Polynomial.degree_map_eq_of_injective Subtype.val_injective]
    exact Polynomial.degree_ne_of_natDegree_ne (w795580 ▸ hp1)
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_root _ hd
  have hx0 : Polynomial.eval₂ A.subtype x q = 0 := by
    rw [Polynomial.IsRoot, Polynomial.eval_map] at hx; exact hx
  have hint : IsIntegral A x := ⟨q, hqm, hx0⟩
  obtain ⟨y, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.1 hint
  refine ⟨τ y, ?_⟩
  rw [← hq, Polynomial.eval_map, Polynomial.eval₂_hom]
  have : Polynomial.eval y q = 0 := by
    apply Subtype.val_injective
    have := Polynomial.eval₂_hom A.subtype y (p := q)
    simp only [ValuationSubring.coe_subtype] at this
    rw [← this]; simpa using hx0
  rw [this, map_zero]

theorem w641527 {F k : Type} [Field F] [Field k] [Algebra F k] (B : ValuationSubring k)
    (a : k) (ha : IsAlgebraic F a) : ∃ p : F[X], (∀ i, algebraMap F k (p.coeff i) ∈ B) ∧
      (∃ i, B.valuation (algebraMap F k (p.coeff i)) = 1) ∧ aeval a p = 0 := by
  obtain ⟨p, hp0, hpa⟩ := ha
  obtain ⟨i, hi, hmax⟩ := p.support.exists_max_image
    (fun j => B.valuation (algebraMap F k (p.coeff j))) (Polynomial.nonempty_support_iff.2 hp0)
  have hc : p.coeff i ≠ 0 := Polynomial.mem_support_iff.1 hi
  have w573381 : B.valuation (algebraMap F k (p.coeff i)) ≠ 0 := by
    rw [Valuation.ne_zero_iff]; exact (_root_.map_ne_zero _).2 hc
  refine ⟨Polynomial.C (p.coeff i)⁻¹ * p, fun j => ?_, ⟨i, ?_⟩, ?_⟩
  · rw [Polynomial.coeff_C_mul, ← B.valuation_le_one_iff, map_mul, map_mul, map_inv₀, map_inv₀]
    by_cases hj : j ∈ p.support
    · exact (inv_mul_le_one₀ (zero_lt_iff.2 w573381)).2 (hmax j hj)
    · rw [Polynomial.notMem_support_iff.1 hj]; simp
  · rw [Polynomial.coeff_C_mul, inv_mul_cancel₀ hc]; simp
  · simp [hpa]

theorem w366235 {K L : Type} [Field K] [Field L] [Algebra K L] (V : ValuationSubring K) :
    ∃ W : ValuationSubring L, (∀ f ∈ V, algebraMap K L f ∈ W) ∧
      ∀ f ∈ V, (algebraMap K L f)⁻¹ ∈ W → f⁻¹ ∈ V := by
  obtain ⟨W, hle, hloc⟩ := LocalSubring.exists_le_valuationSubring
    (LocalSubring.map (algebraMap K L) V.toLocalSubring)
  refine ⟨W, fun f hf => hle ⟨f, hf, rfl⟩, fun f hf hinv => ?_⟩
  by_cases h0 : f = 0
  · simp [h0]
  let y : (LocalSubring.map (algebraMap K L) V.toLocalSubring).toSubring :=
    ⟨algebraMap K L f, ⟨f, hf, rfl⟩⟩
  have hu : IsUnit (Subring.inclusion hle y) :=
    IsUnit.of_mul_eq_one ⟨_, hinv⟩ (Subtype.ext (by simp [y, h0]))
  have hy : IsUnit y := isUnit_of_map_unit _ _ hu
  obtain ⟨z, hz⟩ := hy.exists_right_inv
  obtain ⟨g, hg, w101753⟩ := z.2
  have hfg : algebraMap K L (f * g) = 1 := by
    rw [map_mul, w101753]; simpa [y] using congrArg Subtype.val hz
  have : f * g = 1 := (algebraMap K L).injective (by rw [hfg, map_one])
  rw [inv_eq_of_mul_eq_one_right this]; exact hg

end w159766

theorem w802756 : w132977 := by
  intro hE hFG hEF w936943 hDL _
  intro F K k L _ _ _ _ _ _ _ _ _ _ _ _ _ g w hadj hgen w418967
  obtain ⟨V, κ, w763331, _, _, _, w873201, φ, hV, w401770, hcon, w485161, hφ, w795580⟩ := w418967
  have hfin : Finite κ := by
    let D : w705092.Field.v760493 F K g :=
      { w := w, O := (V.comap (algebraMap F K)).toSubring, V := V, κ := κ, L := w763331, ρ := w873201,
        φ := φ, mem := fun a => ⟨hV a, hV a⟩, w069986 := w401770, constants := hcon,
        w236986 := ⟨hgen, w485161⟩, regular := ⟨hφ, w795580⟩ }
    exact (hE.regular F K g D).1
  have : PerfectField κ := PerfectField.ofFinite
  have w683662 : w199692 F K := (((hFG F K).1 g).1 hgen).1
  have w311854 : w199692 κ w763331 := (((hFG κ w763331).1 g).1 w485161).1
  have w195420 : φ.1 ∉ (algebraMap F K).range := by
    rintro ⟨a, ha⟩
    apply hφ
    have : w873201 φ ∈ ((algebraMap κ w763331).range : Set w763331) := by
      rw [← hcon]; exact ⟨φ, ⟨a, ha⟩, rfl⟩
    exact this
  have w345049 := hgen.2 φ.1 w195420
  have : IsAlgClosed k := IsAlgClosure.isAlgClosed F
  have : Algebra.IsAlgebraic F k := IsAlgClosure.isAlgebraic
  obtain ⟨w637911, w982746⟩ := (hEF F K k L w683662 inferInstance hadj).2.2 φ.1 w345049.1
  obtain ⟨W, hWV, w527015⟩ := w159766.w366235 (L := L) V
  let ι : V →+* W := (algebraMap K L).restrict V W hWV
  have w354899 : ∀ y : W, IsLocalRing.residue W y = 0 ↔ ¬ IsUnit y := fun y => by
    rw [IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  have w143720 : ∀ a, algebraMap F L a ∈ W ↔ w a ≤ 1 := by
    intro a
    rw [IsScalarTower.algebraMap_apply F K L]
    refine ⟨fun h => ?_, fun h => hWV _ ((hV a).2 h)⟩
    by_contra hw
    have w869904 : algebraMap F K a ∉ V := fun h' => hw ((hV a).1 h')
    have hinv : (algebraMap F K a)⁻¹ ∈ V := (V.mem_or_inv_mem _).resolve_left w869904
    exact w869904 (by simpa using w527015 _ hinv (by simpa using h))
  have w441061 : RingHom.ker w873201 ≤ RingHom.ker ((IsLocalRing.residue W).comp ι) := by
    intro v w573381
    rw [RingHom.mem_ker] at w573381 ⊢
    rw [RingHom.comp_apply, w354899]
    intro hu
    have h0 : (v : K) ≠ 0 := by
      intro h0
      have : ι v = 0 := Subtype.ext (by simp [ι, h0])
      exact not_isUnit_zero (this ▸ hu)
    have hvu : IsUnit v := w159766.w056474 V v h0
      (w527015 v v.2 (w159766.w886453 W (ι v) hu))
    exact (hvu.map w873201).ne_zero w573381
  let ψ : w763331 →+* IsLocalRing.ResidueField W := w873201.liftOfSurjective w401770 ⟨_, w441061⟩
  have hψ : ∀ v, ψ (w873201 v) = IsLocalRing.residue W (ι v) := fun v =>
    RingHom.liftOfSurjective_comp_apply w873201 w401770 ⟨_, w441061⟩ v
  letI : Algebra w763331 (IsLocalRing.ResidueField W) := ψ.toAlgebra
  letI : Algebra κ (IsLocalRing.ResidueField W) := (ψ.comp (algebraMap κ w763331)).toAlgebra
  have : IsScalarTower κ w763331 (IsLocalRing.ResidueField W) :=
    IsScalarTower.of_algebraMap_eq fun _ => rfl
  let w371044 := W.comap (algebraMap k L)
  let r : w371044 →+* W := (algebraMap k L).restrict w371044 W fun _ h => h
  let θ : w371044 →+* IsLocalRing.ResidueField W := (IsLocalRing.residue W).comp r
  have w675890 : ∀ c : κ, algebraMap κ (IsLocalRing.ResidueField W) c ∈ θ.range := by
    intro c
    have hc : algebraMap κ w763331 c ∈ w873201 '' {f | f.1 ∈ (algebraMap F K).range} := by
      rw [hcon]; exact ⟨c, rfl⟩
    obtain ⟨v, ⟨a, ha⟩, w573381⟩ := hc
    have hka : algebraMap k L (algebraMap F k a) = algebraMap K L v := by
      rw [← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply F K L, ha]
    refine ⟨⟨algebraMap F k a, ?_⟩, ?_⟩
    · show algebraMap k L (algebraMap F k a) ∈ W
      rw [hka]; exact hWV _ v.2
    · show IsLocalRing.residue W _ = ψ (algebraMap κ w763331 c)
      rw [← w573381, hψ]; congr 1; exact Subtype.ext hka
  have w921154 : ∀ x ∈ θ.range, x⁻¹ ∈ θ.range := by
    rintro _ ⟨a, rfl⟩
    by_cases h : θ a = 0
    · rw [h, inv_zero]; exact zero_mem _
    have hu : IsUnit (r a) := by
      by_contra hn; exact h ((w354899 _).2 hn)
    have hinv := w159766.w886453 W _ hu
    have ha0 : (a : k) ≠ 0 := fun h0 => h (by rw [show a = 0 from Subtype.ext h0, map_zero])
    refine ⟨⟨(a : k)⁻¹, ?_⟩, ?_⟩
    · show algebraMap k L (a : k)⁻¹ ∈ W
      rw [map_inv₀]; exact hinv
    · apply eq_inv_of_mul_eq_one_left
      rw [← map_mul]
      convert map_one θ
      exact Subtype.ext (inv_mul_cancel₀ ha0)
  let w761530 : Subalgebra κ (IsLocalRing.ResidueField W) :=
    { θ.range.toSubsemiring with algebraMap_mem' := w675890 }
  let w180600 : IntermediateField κ (IsLocalRing.ResidueField W) := w761530.toIntermediateField w921154
  let τ : w371044 →+* w180600 := θ.codRestrict w180600 fun a => ⟨a, rfl⟩
  have hτ : Function.Surjective τ := by
    rintro ⟨_, a, rfl⟩; exact ⟨a, rfl⟩
  have : IsAlgClosed w180600 := w159766.w065006 w371044 τ hτ
  let O := V.comap (algebraMap F K)
  let w796585 : O →+* V := (algebraMap F K).restrict O V fun _ h => h
  have w732630 : ∀ o : O, w873201 (w796585 o) ∈ (algebraMap κ w763331).range := fun o => by
    have : w873201 (w796585 o) ∈ ((algebraMap κ w763331).range : Set w763331) := by
      rw [← hcon]; exact ⟨w796585 o, ⟨o, rfl⟩, rfl⟩
    exact this
  let w977435 : κ ≃+* (algebraMap κ w763331).range := RingEquiv.ofBijective (algebraMap κ w763331).rangeRestrict
    ⟨fun x y h => (algebraMap κ w763331).injective (congrArg Subtype.val h),
      (algebraMap κ w763331).rangeRestrict_surjective⟩
  let σ : O →+* κ := w977435.symm.toRingHom.comp ((w873201.comp w796585).codRestrict _ w732630)
  have hσ : ∀ o, algebraMap κ w763331 (σ o) = w873201 (w796585 o) := fun o =>
    congrArg Subtype.val (w977435.apply_symm_apply ⟨w873201 (w796585 o), w732630 o⟩)
  have hγ : ∀ x ∈ O, algebraMap F L x ∈ W := fun x hx => by
    rw [IsScalarTower.algebraMap_apply F K L]; exact hWV _ hx
  let γ : O →+* W := (algebraMap F L).restrict O W hγ
  have w873704 : (algebraMap κ (IsLocalRing.ResidueField W)).comp σ =
      (IsLocalRing.residue W).comp γ := by
    ext o
    show ψ (algebraMap κ w763331 (σ o)) = _
    rw [hσ, hψ]
    exact congrArg (IsLocalRing.residue W)
      (Subtype.ext (IsScalarTower.algebraMap_apply F K L _).symm)
  have halg : ∀ a : w371044, IsAlgebraic κ (θ a) := by
    intro a
    have ha : IsAlgebraic F (algebraMap k L a) :=
      (Algebra.IsAlgebraic.isAlgebraic (a : k)).algHom (IsScalarTower.toAlgHom F k L)
    obtain ⟨p, hpW, ⟨i, hi⟩, hp⟩ := w159766.w641527 W _ ha
    have w175621 : ∀ j, p.coeff j ∈ O := fun j => (hV _).2 ((w143720 _).1 (hpW j))
    obtain ⟨P, hP⟩ := (Polynomial.mem_lifts (f := O.subtype) p).1
      ((Polynomial.lifts_iff_coeff_lifts _).2 fun j => ⟨⟨p.coeff j, w175621 j⟩, rfl⟩)
    have hPc : ∀ j, ((P.coeff j : O) : F) = p.coeff j := fun j => by
      rw [← hP, Polynomial.coeff_map]; rfl
    have w107972 : W.subtype (Polynomial.eval₂ γ (r a) P) = 0 := by
      rw [Polynomial.hom_eval₂]
      have hsub : W.subtype.comp γ = (algebraMap F L).comp O.subtype := rfl
      rw [hsub, ← Polynomial.eval₂_map, hP]
      show Polynomial.eval₂ (algebraMap F L) (algebraMap k L a) p = 0
      rw [← Polynomial.aeval_def]; exact hp
    refine ⟨P.map σ, fun h0 => ?_, ?_⟩
    · have hc : σ (P.coeff i) = 0 := by rw [← Polynomial.coeff_map, h0, Polynomial.coeff_zero]
      have hu : IsUnit (γ (P.coeff i)) := by
        rw [ValuationSubring.valuation_eq_one_iff]
        show W.valuation (algebraMap F L (P.coeff i : F)) = 1
        rw [hPc]; exact hi
      have := congrArg (algebraMap κ (IsLocalRing.ResidueField W)) hc
      rw [map_zero, ← RingHom.comp_apply, w873704, RingHom.comp_apply, w354899] at this
      exact this hu
    · rw [Polynomial.aeval_def, Polynomial.eval₂_map, w873704]
      show Polynomial.eval₂ ((IsLocalRing.residue W).comp γ) (IsLocalRing.residue W (r a)) P = 0
      rw [← Polynomial.hom_eval₂]
      have h0 : Polynomial.eval₂ γ (r a) P = 0 := by
        apply Subtype.val_injective
        show W.subtype _ = 0
        exact w107972
      rw [h0, map_zero]
  have w602530 : Algebra.IsAlgebraic κ w180600 := by
    refine ⟨fun x => ?_⟩
    obtain ⟨a, rfl⟩ := hτ x
    rw [IntermediateField.isAlgebraic_iff]
    exact halg a
  let K' : IntermediateField w180600 (IsLocalRing.ResidueField W) :=
    IntermediateField.adjoin w180600 (Set.range ψ)
  have w570019 : ∀ z, ψ z ∈ K' := fun z => IntermediateField.subset_adjoin _ _ ⟨z, rfl⟩
  letI : Algebra w763331 K' := (ψ.codRestrict K' w570019).toAlgebra
  have : IsScalarTower κ w763331 K' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower κ w180600 K' := inferInstance
  have w290120 : IntermediateField.adjoin w180600 (Set.range (algebraMap w763331 K')) = ⊤ := by
    apply IntermediateField.lift_injective
    rw [IntermediateField.lift_adjoin, IntermediateField.lift_top, ← Set.range_comp]
    rfl
  have w627932 : Transcendental κ (w873201 φ) := (w485161.2 (w873201 φ) hφ).1
  obtain ⟨w427761, w951665⟩ := (hEF κ w763331 w180600 K' w311854 w602530 w290120).2.2 (w873201 φ) w627932
  have w457322 : Transcendental w180600 (ψ (w873201 φ)) :=
    (transcendental_algebraMap_iff (R := w180600) (S := K') (A := IsLocalRing.ResidueField W)
      Subtype.val_injective).2 w427761
  have hxy : IsLocalRing.residue W (ι φ) = ψ (w873201 φ) := (hψ φ).symm
  have hsub : IsLocalRing.residue W '' {f : W | f.1 ∈ (algebraMap k L).range} ⊆
      (algebraMap w180600 (IsLocalRing.ResidueField W)).range := by
    rintro _ ⟨f, ⟨a, ha⟩, rfl⟩
    refine ⟨τ ⟨a, show algebraMap k L a ∈ W from ha ▸ f.2⟩, ?_⟩
    show θ _ = _
    exact congrArg (IsLocalRing.residue W) (Subtype.ext ha)
  have w272926 : FiniteDimensional (IntermediateField.adjoin k {(ι φ).1}) L := by
    have : 0 < Module.finrank (IntermediateField.adjoin k {(ι φ).1}) L := by
      have := w345049.2.1
      show 0 < Module.finrank (IntermediateField.adjoin k {algebraMap K L φ.1}) L
      rw [w982746]; exact Module.finrank_pos
    exact Module.finite_of_finrank_pos this
  obtain ⟨w042158, w828594⟩ := (hDL k L w180600 (IsLocalRing.ResidueField W) W (IsLocalRing.residue W)
    (ι φ) IsLocalRing.residue_surjective hsub (hxy ▸ w457322)).2 w272926
  rw [hxy] at w042158 w828594
  let y' : K' := algebraMap w763331 K' (w873201 φ)
  have w116322 : IntermediateField.adjoin w180600 {ψ (w873201 φ)} ≤ K' :=
    IntermediateField.adjoin_simple_le_iff.2 (w570019 _)
  have hrel : (IntermediateField.adjoin w180600 {ψ (w873201 φ)}).relfinrank K' =
      Module.finrank (IntermediateField.adjoin w180600 {y'}) K' := by
    have h1 := IntermediateField.relfinrank_map_map (IntermediateField.adjoin w180600 {y'}) ⊤ K'.val
    rw [← IntermediateField.relfinrank_top_right, ← h1]
    congr 1
    · exact (IntermediateField.lift_adjoin_simple w180600 K' y').symm
    · exact (IntermediateField.lift_top w180600 K').symm
  have hmul := IntermediateField.relfinrank_mul_finrank_top w116322
  rw [hrel, w951665, w795580] at hmul
  have hN : 0 < Module.finrank (IntermediateField.adjoin F {φ.1}) K := by
    have := w345049.2.1; exact Module.finrank_pos
  have hpos : 0 < Module.finrank (IntermediateField.adjoin w180600 {ψ (w873201 φ)})
      (IsLocalRing.ResidueField W) := Module.finrank_pos
  have w400025 : Module.finrank (IntermediateField.adjoin w180600 {ψ (w873201 φ)})
      (IsLocalRing.ResidueField W) ≤ Module.finrank (IntermediateField.adjoin F {φ.1}) K :=
    w828594.trans_eq w982746
  have hm : Module.finrank K' (IsLocalRing.ResidueField W) = 1 := by
    rcases Nat.lt_trichotomy (Module.finrank K' (IsLocalRing.ResidueField W)) 1 with h | h | h
    · have h0 : Module.finrank K' (IsLocalRing.ResidueField W) = 0 := by omega
      rw [h0, mul_zero] at hmul; omega
    · exact h
    · nlinarith
  have w677474 : K' = ⊤ := top_le_iff.1 (IntermediateField.relfinrank_eq_one_iff.1
    (by rw [IntermediateField.relfinrank_top_right]; exact hm))
  rw [hm, mul_one] at hmul
  have w987274 : w782387 w180600 (IsLocalRing.ResidueField W) g :=
    w936943 κ w763331 w180600 (IsLocalRing.ResidueField W) w311854 w602530 w677474 g w485161
  have w085993 : IntermediateField.adjoin w180600
      (IsLocalRing.residue W '' {f : W | f.1 ∈ (algebraMap K L).range}) = ⊤ := by
    rw [eq_top_iff, ← w677474]
    refine IntermediateField.adjoin_le_iff.2 ?_
    rintro _ ⟨z, rfl⟩
    obtain ⟨v, rfl⟩ := w401770 z
    exact IntermediateField.subset_adjoin _ _ ⟨ι v, ⟨v.1, rfl⟩, (hψ v).symm⟩
  refine ⟨w180600, IsLocalRing.ResidueField W, inferInstance, inferInstance, inferInstance,
    inferInstance, W, IsLocalRing.residue W, τ, ι φ, IsLocalRing.residue_surjective, hτ,
    fun a => rfl, w143720, w987274, ⟨φ.1, rfl⟩, hxy ▸ w457322, ?_, w085993⟩
  rw [hxy, ← hmul]
  exact w982746.symm

end w439130.w285463
