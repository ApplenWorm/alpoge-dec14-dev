import P.M25736

noncomputable section

namespace w439130.w893729.Scheme

open Module w902588 IntermediateField NumberField w848704 w285463 KaehlerDifferential AlgebraicGeometry
open scoped Classical TensorProduct

namespace w957354

open Height Finset

theorem w343465 {K : Type} [Field K] [NumberField K] (g : InfinitePlace K → ℝ) :
    ∏ w : InfinitePlace K, g w ^ w.mult = ∏ φ : K →+* ℂ, g (InfinitePlace.mk φ) := by
  classical
  rw [← Finset.prod_fiberwise Finset.univ InfinitePlace.mk (fun φ => g (InfinitePlace.mk φ))]
  refine Finset.prod_congr rfl fun w _ => ?_
  rw [Finset.prod_congr rfl (g := fun _ => g w) (fun φ hφ => by rw [(Finset.mem_filter.mp hφ).2]),
    Finset.prod_const, InfinitePlace.card_filter_mk_eq]

theorem w168657 {L F : Type} [Field L] [Field F] [NumberField L] [NumberField F] [Algebra L F]
    (ψ : L →+* ℂ) :
    Nat.card {φ : F →+* ℂ // φ.comp (algebraMap L F) = ψ} = finrank L F := by
  let _ : Algebra L ℂ := ψ.toAlgebra
  rw [← AlgHom.card L F ℂ, ← Nat.card_eq_fintype_card]
  exact Nat.card_congr
    { toFun := fun φ => { toRingHom := φ.1, commutes' := fun a => RingHom.congr_fun φ.2 a }
      invFun := fun f => ⟨f.toRingHom, by ext a; exact f.commutes a⟩
      left_inv := fun φ => rfl
      right_inv := fun f => rfl }

theorem w550907 {L F : Type} [Field L] [Field F] [NumberField L] [NumberField F] [Algebra L F]
    (f : InfinitePlace L → ℝ) :
    ∏ w : InfinitePlace F, f (w.comap (algebraMap L F)) ^ w.mult =
      (∏ v : InfinitePlace L, f v ^ v.mult) ^ finrank L F := by
  classical
  rw [w343465 (fun w => f (w.comap (algebraMap L F))), w343465 f, ← Finset.prod_pow]
  simp_rw [InfinitePlace.comap_mk]
  rw [← Finset.prod_fiberwise Finset.univ (fun φ : F →+* ℂ => φ.comp (algebraMap L F))
    (fun φ => f (InfinitePlace.mk (φ.comp (algebraMap L F))))]
  refine Finset.prod_congr rfl fun ψ _ => ?_
  rw [Finset.prod_congr rfl (g := fun _ => f (InfinitePlace.mk ψ))
    (fun φ hφ => by rw [(Finset.mem_filter.mp hφ).2]), Finset.prod_const]
  congr 1
  rw [← w168657 (F := F) ψ, Nat.card_eq_fintype_card, Fintype.card_subtype]

theorem w521746 {L F : Type} [Field L] [Field F] [NumberField L] [NumberField F] [Algebra L F]
    {ι : Type} [Finite ι] (y : ι → 𝓞 L) (hy : y ≠ 0) :
    mulHeight (fun i => algebraMap L F (y i)) = mulHeight (fun i => (y i : L)) ^ finrank L F := by
  classical
  set y' : ι → 𝓞 F := fun i => algebraMap (𝓞 L) (𝓞 F) (y i) with hy'
  have hc : ∀ i, ((y' i : 𝓞 F) : F) = algebraMap L F (y i) := fun i => rfl
  have hyL : (fun i => (y i : L)) ≠ 0 := by
    intro h; apply hy; funext i; exact RingOfIntegers.coe_injective (by simpa using congrFun h i)
  have w726112 : (fun i => algebraMap L F (y i)) ≠ 0 := by
    intro h; apply hyL; funext i; exact (algebraMap L F).injective (by simpa using congrFun h i)
  have w782155 : y' ≠ 0 := by
    intro h; apply w726112; funext i; rw [← hc i, congrFun h i]; simp
  have h1 := NumberField.absNorm_mul_finprod_finitePlace_eq_one hy
  have h2 := NumberField.absNorm_mul_finprod_finitePlace_eq_one w782155
  have w477261 : Ideal.span (Set.range y') =
      Ideal.map (algebraMap (𝓞 L) (𝓞 F)) (Ideal.span (Set.range y)) := by
    rw [Ideal.map_span, ← Set.range_comp]; rfl
  rw [w477261, Ideal.absNorm_algebraMap, ← IsFractionRing.finrank_eq (𝓞 L) L (𝓞 F) F] at h2
  rw [NumberField.mulHeight_eq w726112, NumberField.mulHeight_eq hyL]
  have hinf := w550907 (F := F) (fun v : InfinitePlace L => ⨆ i, v (y i : L))
  simp only [InfinitePlace.comap_apply] at hinf
  rw [hinf]
  set N : ℝ := (Ideal.absNorm (Ideal.span (Set.range y)) : ℝ)
  have hN : N ≠ 0 := by
    intro h0; rw [h0] at h1; simp at h1
  have e1 : ∏ᶠ (v : FinitePlace L), ⨆ i, v (y i : L) = N⁻¹ := eq_inv_of_mul_eq_one_right h1
  have e2 : ∏ᶠ (v : FinitePlace F), ⨆ i, v (algebraMap L F (y i)) = (N ^ finrank L F)⁻¹ := by
    refine eq_inv_of_mul_eq_one_right ?_
    push_cast at h2; simpa [hc, N] using h2
  rw [e1, e2, mul_pow, inv_pow]

theorem w403990 {L F : Type} [Field L] [Field F] [NumberField L] [NumberField F] [Algebra L F]
    {ι : Type} [Fintype ι] (x : ι → L) :
    mulHeight (fun i => algebraMap L F (x i)) = mulHeight x ^ finrank L F := by
  classical
  by_cases hx : x = 0
  · subst hx; simp [mulHeight_zero]
  have hint : ∀ i, ∃ n : ℕ, n ≠ 0 ∧ IsIntegral ℤ ((n : L) * x i) := fun i => by
    obtain ⟨n, hn, -, h⟩ := NumberField.exists_nat_le_mulHeight₁ (x i); exact ⟨n, hn, h⟩
  choose n hn hni using hint
  set M : ℕ := ∏ i, n i
  have hM : M ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hn i
  have w483325 : ∀ i, IsIntegral ℤ ((M : L) * x i) := fun i => by
    have : (M : L) * x i = ((∏ j ∈ Finset.univ.erase i, n j : ℕ) : L) * ((n i : L) * x i) := by
      rw [← mul_assoc, ← Nat.cast_mul, Finset.prod_erase_mul _ _ (Finset.mem_univ i)]
    rw [this]; exact IsIntegral.mul (isIntegral_natCast _) (hni i)
  let y : ι → 𝓞 L := fun i => ⟨(M : L) * x i, w483325 i⟩
  have hy : y ≠ 0 := by
    intro h; apply hx; funext i
    have h3 : (M : L) * x i = 0 := by
      have := congrArg (fun t : 𝓞 L => (t : L)) (congrFun h i)
      exact this.trans (by simp)
    exact (mul_eq_zero.mp h3).resolve_left (by exact_mod_cast hM)
  have eL : (fun i => (y i : L)) = (M : L) • x := by funext i; rfl
  have w772004 : (fun i => algebraMap L F (y i)) = (M : F) • fun i => algebraMap L F (x i) := by
    funext i
    show algebraMap L F ((M : L) * x i) = (M : F) * algebraMap L F (x i)
    rw [map_mul, map_natCast]
  have h := w521746 (F := F) y hy
  rw [eL, w772004, mulHeight_smul_eq_mulHeight _ (by exact_mod_cast hM),
    mulHeight_smul_eq_mulHeight _ (by exact_mod_cast hM)] at h
  exact h

theorem w115907 {L F : Type} [Field L] [Field F] [NumberField L] [NumberField F] [Algebra L F]
    {ι : Type} [Fintype ι] (x : ι → L) :
    logHeight (fun i => algebraMap L F (x i)) = finrank L F * logHeight x := by
  rw [logHeight_eq_log_mulHeight, logHeight_eq_log_mulHeight, w403990, Real.log_pow]

theorem w002027 {F : Type} [Field F] [NumberField F] {ι : Type} [Fintype ι]
    (b : ι → F) : logHeight (fun o : Option ι => o.elim 1 b) ≤ ∑ i, logHeight₁ (b i) := by
  classical
  have h0 : ∀ i, (![b i, 1] : Fin 2 → F) ≠ 0 := fun i h => by simpa using congrFun h 1
  have w728137 := logHeight_fun_prod_eq (x := fun i => (![b i, 1] : Fin 2 → F)) h0
  simp only [← logHeight₁_eq_logHeight] at w728137
  rw [← w728137]
  let f : Option ι → ι → Fin 2 := fun o a => o.elim 1 fun i => if a = i then 0 else 1
  have hf : (fun o : Option ι => o.elim 1 b) =
      (fun I : ι → Fin 2 => ∏ a, (![b a, 1] : Fin 2 → F) (I a)) ∘ f := by
    funext o
    cases o with
    | none => simp [f]
    | some i =>
      simp only [Function.comp_apply, f, Option.elim_some]
      rw [Finset.prod_eq_single i]
      · simp
      · intro a _ ha; simp [ha]
      · simp
  rw [hf]
  exact logHeight_comp_le _ _

end w957354

namespace w957354

open Height Finset

def pull {A B C : Type} [Ring A] [Ring B] [Ring C] (ι : B →+* C) (hι : Function.Injective ι)
    (f : A →+* C) (h : ∀ a, ∃ b, f a = ι b) : A →+* B where
  toFun a := (h a).choose
  map_one' := hι (by rw [← (h 1).choose_spec, map_one, map_one])
  map_mul' a b := by
    have hs : ∀ a, ι (h a).choose = f a := fun a => (h a).choose_spec.symm
    exact hι (by rw [hs (a * b), map_mul ι, hs a, hs b, map_mul f])
  map_zero' := hι (by rw [← (h 0).choose_spec, map_zero, map_zero])
  map_add' a b := by
    have hs : ∀ a, ι (h a).choose = f a := fun a => (h a).choose_spec.symm
    exact hι (by rw [hs (a + b), map_add ι, hs a, hs b, map_add f])

theorem w037788 {A B C : Type} [Ring A] [Ring B] [Ring C] (ι : B →+* C)
    (hι : Function.Injective ι) (f : A →+* C) (h : ∀ a, ∃ b, f a = ι b) (a : A) :
    ι (pull ι hι f h a) = f a := (h a).choose_spec.symm

theorem v050269 {F : Type} [Field F] [NumberField F] [Algebra F w687479] {ι : Type} [Fintype ι]
    (b : ι → F) :
    (finrank ℚ F : ℝ) * w848704.v319926 (fun o : Option ι => o.elim 1 fun i => algebraMap F w687479 (b i))
      ≤ ∑ i, logHeight₁ (b i) := by
  classical
  set x : Option ι → w687479 := fun o => o.elim 1 fun i => algebraMap F w687479 (b i) with w099048
  let φ : F →ₐ[ℚ] w687479 := (algebraMap F w687479).toRatAlgHom
  have hle : w848704.w930994 x ≤ φ.fieldRange := by
    rw [w848704.w930994, IntermediateField.adjoin_le_iff]
    rintro _ ⟨o, rfl⟩
    rw [SetLike.mem_coe, AlgHom.mem_fieldRange]
    cases o with
    | none => exact ⟨1, map_one φ⟩
    | some i => exact ⟨b i, rfl⟩
  have hpre : ∀ l : w848704.w930994 x, ∃ a : F, algebraMap (w848704.w930994 x) w687479 l =
      algebraMap F w687479 a := fun l => by
    obtain ⟨a, ha⟩ := AlgHom.mem_fieldRange.mp (hle l.2)
    exact ⟨a, ha.symm⟩
  let e : w848704.w930994 x →+* F :=
    pull (algebraMap F w687479) (algebraMap F w687479).injective (algebraMap (w848704.w930994 x) w687479) hpre
  let _ : Algebra (w848704.w930994 x) F := e.toAlgebra
  have : IsScalarTower ℚ (w848704.w930994 x) F := IsScalarTower.of_algebraMap_eq fun r =>
    RingHom.congr_fun (RingHom.ext_rat (algebraMap ℚ F)
      ((algebraMap (w848704.w930994 x) F).comp (algebraMap ℚ (w848704.w930994 x)))) r
  let w229205 : Option ι → w848704.w930994 x := fun o =>
    ⟨x o, IntermediateField.subset_adjoin ℚ _ ⟨o, rfl⟩⟩
  have hxL : (fun o => algebraMap (w848704.w930994 x) F (w229205 o)) =
      fun o : Option ι => o.elim 1 b := by
    funext o
    apply (algebraMap F w687479).injective
    rw [show algebraMap (w848704.w930994 x) F (w229205 o) = e (w229205 o) from rfl, w037788]
    cases o with
    | none => simp [w229205, x]
    | some i => rfl
  have w428092 := w115907 (F := F) w229205
  rw [hxL] at w428092
  have hH : w848704.v319926 x = logHeight w229205 / (finrank ℚ (w848704.w930994 x) : ℝ) := rfl
  have hrank := Module.finrank_mul_finrank ℚ (w848704.w930994 x) F
  have hpos : (0 : ℝ) < finrank ℚ (w848704.w930994 x) := by exact_mod_cast Module.finrank_pos
  calc (finrank ℚ F : ℝ) * w848704.v319926 x
      = finrank (w848704.w930994 x) F * logHeight w229205 := by
        rw [hH, ← hrank]; push_cast; field_simp
    _ = logHeight (fun o : Option ι => o.elim 1 b) := w428092.symm
    _ ≤ ∑ i, logHeight₁ (b i) := w002027 b

theorem w006465 {K : Type} [Field K] [Algebra w687479 K] (j : K →+* K) (c : w687479) :
    ∃ c', j (algebraMap w687479 K c) = algebraMap w687479 K c' := by
  obtain ⟨p, hp0, hpc⟩ := (IsFractionRing.isAlgebraic_iff ℤ ℚ w687479).mpr
    (Algebra.IsAlgebraic.isAlgebraic c)
  set q : Polynomial w687479 := p.map (Int.castRingHom w687479)
  have w190203 : q ≠ 0 := by
    simpa [q] using (Polynomial.map_ne_zero_iff (Int.castRingHom w687479).injective_int).mpr hp0
  have w432456 : (q.map (algebraMap w687479 K)).eval (j (algebraMap w687479 K c)) = 0 := by
    rw [Polynomial.map_map, Polynomial.eval_map]
    have : (algebraMap w687479 K).comp (Int.castRingHom w687479) = j.comp (Int.castRingHom K) :=
      RingHom.ext_int _ _
    rw [this, ← Polynomial.hom_eval₂]
    have h2 : Polynomial.eval₂ (Int.castRingHom K) (algebraMap w687479 K c) p =
        algebraMap w687479 K (Polynomial.eval₂ (Int.castRingHom w687479) c p) := by
      rw [Polynomial.hom_eval₂]; congr 1; exact RingHom.ext_int _ _
    rw [h2]
    have h3 : Polynomial.eval₂ (Int.castRingHom w687479) c p = 0 := by
      rw [Polynomial.aeval_def] at hpc
      rwa [show algebraMap ℤ w687479 = Int.castRingHom w687479 from RingHom.ext_int _ _] at hpc
    rw [h3, map_zero, map_zero]
  have hmem : j (algebraMap w687479 K c) ∈ (q.map (algebraMap w687479 K)).roots := by
    rw [Polynomial.mem_roots (Polynomial.map_ne_zero w190203)]; exact w432456
  rw [(IsAlgClosed.splits q).roots_map (algebraMap w687479 K), Multiset.mem_map] at hmem
  obtain ⟨c', -, hc'⟩ := hmem
  exact ⟨c', hc'.symm⟩

theorem w350056 {F K₀ K : Type} [Field F] [Field K₀] [Field K] [Algebra F K₀] [Algebra F w687479]
    [Algebra K₀ K] [Algebra w687479 K] [Algebra F K] [IsScalarTower F K₀ K] [IsScalarTower F w687479 K]
    (ρ : (w687479 ≃ₐ[F] w687479) →* (K ≃+* K))
    (w653026 : ∀ γ c, ρ γ (algebraMap w687479 K c) = algebraMap w687479 K (γ c))
    (w337119 : ∀ γ a, ρ γ (algebraMap K₀ K a) = algebraMap K₀ K a)
    (hadj : IntermediateField.adjoin w687479 (Set.range (algebraMap K₀ K)) = ⊤)
    (j : K ≃+* K) (hj : ∀ a, j (algebraMap K₀ K a) = algebraMap K₀ K a) :
    ∃ γ : w687479 ≃ₐ[F] w687479, ∀ y, j y = ρ γ y := by
  have hi : Function.Injective (algebraMap w687479 K) := (algebraMap w687479 K).injective
  let g := pull (algebraMap w687479 K) hi ((j : K →+* K).comp (algebraMap w687479 K))
    (w006465 (j : K →+* K))
  let g' := pull (algebraMap w687479 K) hi ((j.symm : K →+* K).comp (algebraMap w687479 K))
    (w006465 (j.symm : K →+* K))
  have hg : ∀ c, algebraMap w687479 K (g c) = j (algebraMap w687479 K c) := fun c =>
    w037788 _ hi _ _ c
  have hg' : ∀ c, algebraMap w687479 K (g' c) = j.symm (algebraMap w687479 K c) := fun c =>
    w037788 _ hi _ _ c
  have h1 : g.comp g' = RingHom.id w687479 := by
    ext c; apply hi; simp only [RingHom.comp_apply, RingHom.id_apply, hg, hg',
      RingEquiv.apply_symm_apply]
  have h2 : g'.comp g = RingHom.id w687479 := by
    ext c; apply hi; simp only [RingHom.comp_apply, RingHom.id_apply, hg, hg',
      RingEquiv.symm_apply_apply]
  let γ : w687479 ≃ₐ[F] w687479 := AlgEquiv.ofRingEquiv (f := RingEquiv.ofRingHom g g' h1 h2) fun a => by
    apply hi
    show algebraMap w687479 K (g _) = _
    rw [hg, ← IsScalarTower.algebraMap_apply, IsScalarTower.algebraMap_apply F K₀ K, hj]
  refine ⟨γ, fun y => ?_⟩
  have hle : Subfield.closure (Set.range (algebraMap w687479 K) ∪ Set.range (algebraMap K₀ K)) ≤
      RingHom.eqLocusField (j : K →+* K) ((ρ γ : K ≃+* K) : K →+* K) := by
    rw [Subfield.closure_le]
    rintro _ (⟨c, rfl⟩ | ⟨a, rfl⟩)
    · show j (algebraMap w687479 K c) = ρ γ (algebraMap w687479 K c)
      rw [w653026, ← hg]; rfl
    · show j (algebraMap K₀ K a) = ρ γ (algebraMap K₀ K a)
      rw [hj, w337119]
  rw [← IntermediateField.adjoin_toSubfield, hadj, IntermediateField.top_toSubfield] at hle
  exact hle (Subfield.mem_top y)

end w957354

theorem w957354 : w969870 := by
  intro w900837 F K₀ _ _ _ _ w653367 K _ _ _ _ _ _ _ _ X d hadj hx hD n z G hP
  obtain ⟨⟨ρ, w653026, w337119⟩, hfix, -⟩ := w900837 F K₀ w653367 K X d hadj hx hD
  obtain ⟨w640308, w736210, w137131, w795580⟩ := hP
  have hinj : Function.Injective (algebraMap F w687479) := (algebraMap F w687479).injective
  have hsupp : (G.map (algebraMap F w687479)).support = G.support :=
    MvPolynomial.support_map_of_injective G hinj
  have w829438 : w285463.w486150 n (fun i => algebraMap K₀ K (z i))
      (G.map (algebraMap F w687479)) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [eq_top_iff, ← hadj, IntermediateField.adjoin_le_iff]
      rintro _ ⟨a, rfl⟩
      have ha : a ∈ IntermediateField.adjoin F (Set.range z) := w640308 ▸ IntermediateField.mem_top
      let φ := IsScalarTower.toAlgHom F K₀ K
      have h1 : φ a ∈ (IntermediateField.adjoin F (Set.range z)).map φ := ⟨a, ha, rfl⟩
      rw [IntermediateField.adjoin_map, ← Set.range_comp] at h1
      have hle : IntermediateField.adjoin F (Set.range (φ ∘ z)) ≤
          (IntermediateField.adjoin w687479
            (Set.range fun i => algebraMap K₀ K (z i))).restrictScalars F := by
        rw [IntermediateField.adjoin_le_iff]
        intro y hy
        exact IntermediateField.subset_adjoin w687479 _ hy
      exact hle h1
    · intro h
      exact w736210 (MvPolynomial.map_injective _ hinj (by rw [h, map_zero]))
    · rw [MvPolynomial.aeval_map_algebraMap]
      show MvPolynomial.aeval (algebraMap K₀ K ∘ z) G = 0
      rw [MvPolynomial.aeval_algebraMap_apply, w137131, map_zero]
    · unfold MvPolynomial.totalDegree
      rw [hsupp]
      exact w795580
  let C : w209440 F K n :=
    { ρ := ρ
      z := fun i => algebraMap K₀ K (z i)
      G := G.map (algebraMap F w687479)
      w144029 := w653026
      fix := fun γ i => w337119 γ (z i)
      w284285 := w829438
      rat := fun m => ⟨G.coeff m, (MvPolynomial.coeff_map _ _ _).symm⟩ }
  have hH : C.H = w848704.v319926 (fun o : Option (G.map (algebraMap F w687479)).support =>
      o.elim 1 fun m => algebraMap F w687479 (G.coeff m)) := by
    show ht _ = _
    unfold ht
    congr 1
  refine ⟨C, ?_, ?_, ?_, ?_⟩
  · rw [hH]
    refine (w957354.v050269 (fun m : (G.map (algebraMap F w687479)).support => G.coeff m)).trans
      (le_of_eq ?_)
    rw [Finset.sum_coe_sort (G.map (algebraMap F w687479)).support
      (fun m => Height.logHeight₁ (G.coeff m)),
      hsupp]
    rfl
  · rw [hH]
    unfold w848704.v319926
    exact div_nonneg (Height.logHeight_nonneg _) (Nat.cast_nonneg _)
  · intro y
    constructor
    · intro hy
      refine hfix y fun j hj => ?_
      obtain ⟨γ, hγ⟩ := w957354.w350056 ρ w653026 w337119 hadj j hj
      rw [hγ]
      exact hy γ fun a => γ.commutes a
    · rintro ⟨a, rfl⟩ γ _
      exact w337119 γ a
  · intro E _ _ y hy γ hγ
    have hle : Subfield.closure (Set.range (algebraMap K₀ K) ∪
        Set.range fun a : E => algebraMap w687479 K (up a)) ≤
        RingHom.eqLocusField ((ρ γ : K ≃+* K) : K →+* K) (RingHom.id K) := by
      rw [Subfield.closure_le]
      rintro _ (⟨a, rfl⟩ | ⟨a, rfl⟩)
      · exact w337119 γ a
      · show ρ γ (algebraMap w687479 K (up a)) = algebraMap w687479 K (up a)
        rw [w653026, hγ]
    exact hle hy

end w439130.w893729.Scheme
