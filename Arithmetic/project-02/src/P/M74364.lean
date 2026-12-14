import P.M58841

noncomputable section

namespace w439130.w440473

def w646520 : Prop := ∀ (k L Λ : Type) [Field k] [Algebra k ℂ] [Field L] [Algebra k L] [Fintype Λ] (τ : Λ → Ω[L⁄k]) (m : ℕ)
  (s : L) (y : Option Λ → L), (⊤ : IntermediateField k L).FG → LinearIndependent L τ → 1 ≤ m → s ≠ 0 →
  (∀ V : ValuationSubring L, (∀ a, algebraMap k L a ∈ V) → ∃ c : Λ → L, (∀ i, c i ≠ 0 ∧ (c i)⁻¹ • τ i ∈ w435135 k V) ∧
    s * ∏ i, c i ^ m ∈ V ∧ ∀ j, (s * ∏ i, c i ^ m) * y j ∈ V) → ¬ AlgebraicIndependent k y

end w439130.w440473

namespace w439130.w440473.v633830

section

theorem w074812 {k L : Type} [Field k] [Field L] [Algebra k L] (T : ValuationSubring L → Finset L)
    (hT : ∀ V : ValuationSubring L, (∀ a, algebraMap k L a ∈ V) → ∀ t ∈ T V, t ∈ V) :
    ∃ F : Finset (ValuationSubring L), (∀ W ∈ F, ∀ a, algebraMap k L a ∈ W) ∧
      ∀ V : ValuationSubring L, (∀ a, algebraMap k L a ∈ V) → ∃ W ∈ F, ∀ t ∈ T W, t ∈ V := by
  classical
  by_contra w713276
  push_neg at w713276
  let S := {V : ValuationSubring L // ∀ a, algebraMap k L a ∈ V}
  let emb : S ↪ ValuationSubring L := Function.Embedding.subtype _
  have hP : ∀ F : Finset S, ∀ W ∈ F.map emb, ∀ a, algebraMap k L a ∈ W := by
    intro F W hW a
    obtain ⟨w, -, rfl⟩ := Finset.mem_map.mp hW
    exact w.2 a
  choose V w774620 hVn using fun F : Finset S => w713276 (F.map emb) (hP F)
  let U : Ultrafilter (Finset S) := Ultrafilter.of Filter.atTop
  let W : ValuationSubring L :=
    { carrier := {a | ∀ᶠ F in (U : Filter (Finset S)), a ∈ V F}
      mul_mem' := fun ha hb => (ha.and hb).mono fun F h => mul_mem h.1 h.2
      one_mem' := Filter.Eventually.of_forall fun F => one_mem _
      add_mem' := fun ha hb => (ha.and hb).mono fun F h => add_mem h.1 h.2
      zero_mem' := Filter.Eventually.of_forall fun F => zero_mem _
      neg_mem' := fun ha => ha.mono fun F h => neg_mem h
      mem_or_inv_mem' := fun a => by
        by_cases h : ∀ᶠ F in (U : Filter (Finset S)), a ∈ V F
        · exact Or.inl h
        · right
          exact (Ultrafilter.eventually_not.mpr h).mono fun F hF => ((V F).mem_or_inv_mem a).resolve_left hF }
  have w284395 : ∀ a, algebraMap k L a ∈ W := fun a => Filter.Eventually.of_forall fun F => w774620 F a
  let w : S := ⟨W, w284395⟩
  have h1 : ∀ᶠ F in (U : Filter (Finset S)), ({w} : Finset S) ≤ F :=
    Ultrafilter.of_le (Filter.atTop : Filter (Finset S)) (Filter.eventually_ge_atTop ({w} : Finset S))
  have h2 : ∀ᶠ F in (U : Filter (Finset S)), ∀ t ∈ T W, t ∈ V F :=
    (Filter.eventually_all_finset _).mpr fun t ht => hT W w284395 t ht
  obtain ⟨F, w203289, w392273⟩ := (h1.and h2).exists
  obtain ⟨t, ht, w147913⟩ := hVn F W (Finset.mem_map_of_mem emb (w203289 (Finset.mem_singleton_self w)))
  exact w147913 (w392273 t ht)

end

section

open TensorProduct MvPolynomial

theorem w931604 {w450000 k L : Type} [Field w450000] [Field k] [Field L] [Algebra w450000 k] [Algebra k L] [Algebra w450000 L]
    [IsScalarTower w450000 k L] {σ : Type} (x : σ → L) (G : Set (MvPolynomial σ w450000))
    (hG : Ideal.span (MvPolynomial.map (algebraMap w450000 k) '' G) = RingHom.ker (aeval x : MvPolynomial σ k →ₐ[k] L)) :
    Function.Injective (Algebra.TensorProduct.productMap (IsScalarTower.toAlgHom w450000 k L)
      (IsScalarTower.toAlgHom w450000 (IntermediateField.adjoin w450000 (Set.range x)) L)) ∧
    (IntermediateField.adjoin k (Set.range x) = ⊤ → ∀ z : L, ∃ a b : k ⊗[w450000] IntermediateField.adjoin w450000 (Set.range x),
      z = Algebra.TensorProduct.productMap (IsScalarTower.toAlgHom w450000 k L)
      (IsScalarTower.toAlgHom w450000 (IntermediateField.adjoin w450000 (Set.range x)) L) a /
      Algebra.TensorProduct.productMap (IsScalarTower.toAlgHom w450000 k L)
      (IsScalarTower.toAlgHom w450000 (IntermediateField.adjoin w450000 (Set.range x)) L) b) := by
  classical
  set K0 := IntermediateField.adjoin w450000 (Set.range x)
  set μ := Algebra.TensorProduct.productMap (IsScalarTower.toAlgHom w450000 k L) (IsScalarTower.toAlgHom w450000 K0 L)
  let x0 : σ → K0 := fun i => ⟨x i, IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩⟩
  let w425015 : MvPolynomial σ w450000 →ₐ[w450000] K0 := aeval x0
  have w018247 : ∀ p, (w425015 p : L) = aeval x p := fun p => by
    show algebraMap K0 L (aeval x0 p) = aeval x p
    rw [← MvPolynomial.aeval_algebraMap_apply]
    rfl
  let Φ := Algebra.TensorProduct.map (AlgHom.id k k) w425015
  let e := MvPolynomial.algebraTensorAlgEquiv (σ := σ) w450000 k
  have key : ∀ F : MvPolynomial σ k, μ (Φ (e.symm F)) = aeval x F := by
    intro F
    induction F using MvPolynomial.induction_on with
    | C a =>
      rw [← MvPolynomial.algebraMap_eq, AlgEquiv.commutes, AlgHom.commutes, AlgHom.commutes,
        Algebra.TensorProduct.algebraMap_apply]
      simp [μ]
    | add p q hp hq => rw [map_add, map_add, map_add, map_add, hp, hq]
    | mul_X p i hp =>
      rw [map_mul, map_mul, map_mul, map_mul, hp, algebraTensorAlgEquiv_symm_X]
      simp [μ, Φ, w425015, x0]
  have ker : ∀ F ∈ RingHom.ker (aeval x : MvPolynomial σ k →ₐ[k] L), Φ (e.symm F) = 0 := by
    rw [← hG]
    intro F hF
    have : Ideal.span (MvPolynomial.map (algebraMap w450000 k) '' G) ≤ RingHom.ker (Φ.toRingHom.comp e.symm.toRingHom) := by
      rw [Ideal.span_le]
      rintro _ ⟨g, hg, rfl⟩
      have h1 : e.symm (MvPolynomial.map (algebraMap w450000 k) g) = 1 ⊗ₜ g := by
        rw [AlgEquiv.symm_apply_eq, algebraTensorAlgEquiv_tmul, one_smul]
      have h2 : w425015 g = 0 := by
        apply Subtype.ext
        rw [w018247, ZeroMemClass.coe_zero, ← MvPolynomial.aeval_map_algebraMap k]
        exact (RingHom.mem_ker).mp (hG ▸ Ideal.subset_span ⟨g, hg, rfl⟩)
      change Φ (e.symm _) = 0
      rw [h1]
      simp [Φ, h2]
    exact this hF
  have w348245 : ∀ w : k ⊗[w450000] K0, ∃ (u : k ⊗[w450000] MvPolynomial σ w450000) (q : MvPolynomial σ w450000), w425015 q ≠ 0 ∧
      (1 ⊗ₜ w425015 q) * w = Φ u := by
    intro w
    induction w using TensorProduct.induction_on with
    | zero => exact ⟨0, 1, by simp, by simp⟩
    | tmul κ z =>
      obtain ⟨r, s, hrs⟩ := (IntermediateField.mem_adjoin_range_iff (F := w450000) (i := x) (x := (z : L))).mp z.2
      by_cases hs : w425015 s = 0
      · have hz : z = 0 := by
          apply Subtype.ext
          rw [hrs, ← w018247 s, hs]
          simp
        exact ⟨0, 1, by simp, by simp [hz]⟩
      · refine ⟨κ ⊗ₜ r, s, hs, ?_⟩
        have hz : w425015 s * z = w425015 r := by
          apply Subtype.ext
          rw [MulMemClass.coe_mul, hrs, w018247, w018247, mul_div_cancel₀]
          rwa [← w018247, ne_eq, ZeroMemClass.coe_eq_zero]
        simp [Φ, hz]
    | add w w' h h' =>
      obtain ⟨u, q, hq, hu⟩ := h
      obtain ⟨u', q', hq', hu'⟩ := h'
      refine ⟨(1 ⊗ₜ q') * u + (1 ⊗ₜ q) * u', q * q', by simpa using And.intro hq hq', ?_⟩
      simp only [map_add, map_mul]
      rw [← hu, ← hu']
      simp only [Φ, Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
      have : (1 : k) ⊗ₜ[w450000] (w425015 q * w425015 q') = (1 ⊗ₜ w425015 q) * (1 ⊗ₜ w425015 q') := by
        rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul]
      rw [this]
      ring
  refine ⟨(injective_iff_map_eq_zero μ).mpr fun w hw => ?_, fun hx z => ?_⟩
  · obtain ⟨u, q, hq, hu⟩ := w348245 w
    have h1 : Φ u = 0 := by
      have := key (e u)
      rw [AlgEquiv.symm_apply_apply] at this
      have h0 : aeval x (e u) = 0 := by rw [← this, ← hu, map_mul, hw, mul_zero]
      have := ker (e u) (RingHom.mem_ker.mpr h0)
      rwa [AlgEquiv.symm_apply_apply] at this
    have : (1 ⊗ₜ (w425015 q)⁻¹ : k ⊗[w450000] K0) * ((1 ⊗ₜ w425015 q) * w) = w := by
      rw [← mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, one_mul, inv_mul_cancel₀ hq,
        ← Algebra.TensorProduct.one_def, one_mul]
    rw [← this, hu, h1, mul_zero]
  · have hz : z ∈ IntermediateField.adjoin k (Set.range x) := hx ▸ IntermediateField.mem_top
    obtain ⟨r, s, hrs⟩ := (IntermediateField.mem_adjoin_range_iff (F := k) (i := x) (x := z)).mp hz
    exact ⟨Φ (e.symm r), Φ (e.symm s), by rw [key, key, hrs]⟩

end

section

open KaehlerDifferential TensorProduct

theorem w546630 (w450000 k K0 B L : Type) [Field w450000] [Field k] [Field K0] [CommRing B] [Field L]
    [Algebra w450000 k] [Algebra w450000 K0] [Algebra w450000 B] [Algebra k B] [Algebra K0 B]
    [IsScalarTower w450000 k B] [IsScalarTower w450000 K0 B] [Algebra.IsPushout w450000 k K0 B]
    [Algebra B L] [IsFractionRing B L] [Algebra k L] [Algebra K0 L] [Algebra w450000 L]
    [IsScalarTower k B L] [IsScalarTower K0 B L] [IsScalarTower w450000 K0 L] [IsScalarTower w450000 k L] :
    Function.Injective (KaehlerDifferential.map w450000 k K0 L) := by
  refine (injective_iff_map_eq_zero _).mpr fun x hx => ?_
  by_contra hx0
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_ne_zero K0 hx0
  let e := tensorKaehlerEquiv w450000 k K0 B
  let ψ : Ω[B⁄k] →ₗ[B] B :=
    (AlgebraTensorModule.rid K0 B B).toLinearMap ∘ₗ LinearMap.baseChange B φ ∘ₗ e.symm.toLinearMap
  have h1 : (e.toLinearMap.restrictScalars K0) ∘ₗ TensorProduct.mk K0 B Ω[K0⁄w450000] 1 = map w450000 k K0 B :=
    Derivation.liftKaehlerDifferential_unique _ _ (Derivation.ext fun a => by
      simp [e])
  have h2 : ψ (map w450000 k K0 B x) = algebraMap K0 B (φ x) := by
    rw [← h1]
    simp [ψ, Algebra.algebraMap_eq_smul_one]
  have h3 : map k k B L (map w450000 k K0 B x) = 0 := by
    have : (map k k B L).restrictScalars K0 ∘ₗ map w450000 k K0 B = map w450000 k K0 L :=
      Derivation.liftKaehlerDifferential_unique _ _ (Derivation.ext fun a => by
        simp [map_D, ← IsScalarTower.algebraMap_apply])
    rw [← hx, ← this]
    rfl
  obtain ⟨c, hc⟩ := IsLocalizedModule.exists_of_eq (S := nonZeroDivisors B) (f := map k k B L)
    (h3.trans (map_zero _).symm)
  have h4 := congrArg ψ hc
  rw [smul_zero, map_zero, Submonoid.smul_def, map_smul, h2, smul_eq_mul] at h4
  have h5 : algebraMap K0 B (φ x) = 0 := (mem_nonZeroDivisors_iff.mp c.2).1 _ h4
  apply hφ
  apply (algebraMap K0 L).injective
  rw [IsScalarTower.algebraMap_apply K0 B L, h5, map_zero, map_zero]

end

section

open TensorProduct

theorem w111187 {K : Type} [Field K] (V : ValuationSubring K) {ι : Type} (s : Finset ι) (a : ι → K)
    (h : ∀ i ∈ s, V.valuation (a i) < 1) : V.valuation (∑ i ∈ s, a i) < 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.sum_insert hj]
    exact Valuation.map_add_lt _ (h j (Finset.mem_insert_self _ _))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem w952352 {w450000 k K0 L : Type} [Field w450000] [Field k] [Field K0] [Field L]
    [Algebra w450000 k] [Algebra w450000 K0] [Algebra k L] [Algebra K0 L] [Algebra w450000 L]
    [IsScalarTower w450000 k L] [IsScalarTower w450000 K0 L]
    (hμ : Function.Injective (Algebra.TensorProduct.productMap (IsScalarTower.toAlgHom w450000 k L)
      (IsScalarTower.toAlgHom w450000 K0 L)))
    (w105420 : ValuationSubring K0) (hV0 : ∀ a : w450000, algebraMap w450000 K0 a ∈ w105420) :
    ∃ V : ValuationSubring L, (∀ a : k, algebraMap k L a ∈ V) ∧ V.comap (algebraMap K0 L) = w105420 := by
  classical
  set μ := Algebra.TensorProduct.productMap (IsScalarTower.toAlgHom w450000 k L) (IsScalarTower.toAlgHom w450000 K0 L)
  let w160042 : Subalgebra w450000 K0 := { w105420.toSubring with algebraMap_mem' := hV0 }
  let ι := Algebra.TensorProduct.map (AlgHom.id w450000 k) w160042.val
  let A : Subring L := (μ.comp ι).range.toSubring
  have hmem : ∀ z ∈ w105420, algebraMap K0 L z ∈ A := fun z hz => ⟨1 ⊗ₜ ⟨z, hz⟩, by simp [μ, ι]⟩
  have hk : ∀ a : k, algebraMap k L a ∈ A := fun a => ⟨a ⊗ₜ 1, by simp [μ, ι]⟩
  let I : Ideal A := Ideal.span {a | ∃ m ∈ w105420.nonunits, (a : L) = algebraMap K0 L m}
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_ne_zero w450000 (one_ne_zero : (1 : k) ≠ 0)
  let R : k ⊗[w450000] K0 →ₗ[w450000] K0 := TensorProduct.lift ((LinearMap.lsmul w450000 K0).comp ((φ 1)⁻¹ • φ))
  have hR1 : R 1 = 1 := by simp [R, Algebra.TensorProduct.one_def, hφ]
  have w907243 : ∀ t m, m ∈ w105420.nonunits → w105420.valuation (R (ι t * 1 ⊗ₜ m)) < 1 := by
    intro t m hm
    rw [ValuationSubring.mem_nonunits_iff] at hm
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul κ w =>
      simp only [ι, R, Algebra.TensorProduct.map_tmul, Algebra.TensorProduct.tmul_mul_tmul, lift.tmul,
        LinearMap.comp_apply, LinearMap.lsmul_apply, mul_one, AlgHom.coe_id, id_eq, Subalgebra.coe_val]
      rw [Algebra.smul_def, map_mul, map_mul]
      have h1 : w105420.valuation (algebraMap w450000 K0 (((φ 1)⁻¹ • φ) κ)) ≤ 1 := (w105420.valuation_le_one_iff _).mpr (hV0 _)
      have h2 : w105420.valuation (w : K0) ≤ 1 := (w105420.valuation_le_one_iff _).mpr w.2
      calc _ ≤ w105420.valuation m := by
            rw [← mul_assoc]
            exact mul_le_of_le_one_left' (mul_le_one' h1 h2)
        _ < 1 := hm
    | add t t' h h' =>
      rw [map_add, add_mul, map_add]
      exact Valuation.map_add_lt _ h h'
  have hI : I ≠ ⊤ := by
    intro htop
    have h1 : (1 : A) ∈ I := htop ▸ Submodule.mem_top
    obtain ⟨n, f, g, hfg⟩ := Submodule.mem_span_set'.mp h1
    choose t ht using fun i => (f i).2
    choose m hm hgm using fun i => (g i).2
    have e : μ (∑ i, ι (t i) * 1 ⊗ₜ m i) = μ 1 := by
      rw [map_sum, map_one]
      have := congrArg Subtype.val hfg
      rw [AddSubmonoidClass.coe_finset_sum, OneMemClass.coe_one] at this
      rw [← this]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [smul_eq_mul, MulMemClass.coe_mul, map_mul]
      congr 1
      · exact ht i
      · rw [hgm i]
        simp [μ]
    have := congrArg R (hμ e)
    rw [hR1, map_sum] at this
    have := w111187 w105420 Finset.univ _ fun i _ => w907243 (t i) (m i) (hm i)
    simp_all
  obtain ⟨V, w030833, w623020⟩ := Ideal.image_subset_nonunits_valuationSubring I hI
  refine ⟨V, fun a => w030833 (hk a), ?_⟩
  ext z
  refine ⟨fun hz => ?_, fun hz => w030833 (hmem z hz)⟩
  by_contra w333658
  have w573381 : 1 < w105420.valuation z := by
    rw [← not_le, ValuationSubring.valuation_le_one_iff]
    exact w333658
  have hinv : z⁻¹ ∈ w105420.nonunits := by
    rw [ValuationSubring.mem_nonunits_iff, map_inv₀]
    exact inv_lt_one_of_one_lt₀ w573381
  have w922698 : z ≠ 0 := by rintro rfl; simp at w573381
  have w703215 : (⟨algebraMap K0 L z⁻¹, hmem _ (w105420.nonunits_subset hinv)⟩ : A) ∈ I :=
    Ideal.subset_span ⟨z⁻¹, hinv, rfl⟩
  have := w623020 ⟨_, w703215, rfl⟩
  change algebraMap K0 L z⁻¹ ∈ V.nonunits at this
  rw [ValuationSubring.mem_nonunits_iff] at this
  have hz' : V.valuation (algebraMap K0 L z) ≤ 1 := (V.valuation_le_one_iff _).mpr hz
  have : V.valuation (algebraMap K0 L z * algebraMap K0 L z⁻¹) < 1 := by
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' hz') this
  rw [← map_mul, mul_inv_cancel₀ w922698, map_one, map_one] at this
  exact lt_irrefl _ this

end

section

open TensorProduct

theorem w759204 (E : Type) [Field E] [CharZero E]
    (hE : Cardinal.mk E ≤ Cardinal.continuum) : Nonempty (E →+* ℂ) := by
  let P := MvPolynomial ℂ E
  let F := FractionRing P
  let Ω := AlgebraicClosure F
  let i : E →+* Ω := (algebraMap F Ω).comp ((algebraMap P F).comp (algebraMap E P))
  have hi : Function.Injective i := i.injective
  have : CharZero Ω := charZero_of_injective_ringHom hi
  have hP : Cardinal.mk P = Cardinal.continuum := by
    rw [MvPolynomial.cardinalMk_eq_max, Cardinal.mk_complex]
    exact le_antisymm (max_le (max_le hE le_rfl) Cardinal.aleph0_le_continuum)
      ((le_max_right _ _).trans (le_max_left _ _))
  have w976298 : Cardinal.mk Ω = Cardinal.continuum := by
    apply le_antisymm
    · have h := Algebra.IsAlgebraic.cardinalMk_le_max F Ω
      rw [Cardinal.mk_fractionRing, hP] at h
      exact h.trans (max_le le_rfl Cardinal.aleph0_le_continuum)
    · rw [← hP]
      exact Cardinal.mk_le_of_injective
        ((algebraMap F Ω).injective.comp (IsFractionRing.injective P F))
  obtain ⟨e⟩ := IsAlgClosed.ringEquiv_of_equiv_of_charZero (K := Ω) (L := ℂ)
    (by rw [w976298]; exact Cardinal.aleph0_lt_continuum)
    (Cardinal.eq.1 (w976298.trans Cardinal.mk_complex.symm))
  exact ⟨e.toRingHom.comp i⟩

theorem w066566 {w450000 k K0 L : Type} [Field w450000] [Field k] [Field K0] [Field L]
    [Algebra w450000 k] [Algebra w450000 K0] [Algebra k L] [Algebra K0 L] [Algebra w450000 L]
    [IsScalarTower w450000 k L] [IsScalarTower w450000 K0 L]
    (hμ : Function.Injective (Algebra.TensorProduct.productMap (IsScalarTower.toAlgHom w450000 k L)
      (IsScalarTower.toAlgHom w450000 K0 L)))
    (w762077 : ∀ z : L, ∃ a b : k ⊗[w450000] K0,
      z = Algebra.TensorProduct.productMap (IsScalarTower.toAlgHom w450000 k L) (IsScalarTower.toAlgHom w450000 K0 L) a /
        Algebra.TensorProduct.productMap (IsScalarTower.toAlgHom w450000 k L) (IsScalarTower.toAlgHom w450000 K0 L) b) :
    Function.Injective (KaehlerDifferential.map w450000 k K0 L) := by
  set μ := Algebra.TensorProduct.productMap (IsScalarTower.toAlgHom w450000 k L) (IsScalarTower.toAlgHom w450000 K0 L)
  letI := Algebra.TensorProduct.rightAlgebra (R := w450000) (A := k) (B := K0)
  letI : Algebra (k ⊗[w450000] K0) L := μ.toRingHom.toAlgebra
  haveI : IsScalarTower k (k ⊗[w450000] K0) L := IsScalarTower.of_algebraMap_eq fun a => by
    simp [RingHom.algebraMap_toAlgebra, μ, Algebra.TensorProduct.algebraMap_apply]
  haveI : IsScalarTower K0 (k ⊗[w450000] K0) L := IsScalarTower.of_algebraMap_eq fun a => by
    simp [RingHom.algebraMap_toAlgebra, μ, Algebra.TensorProduct.right_algebraMap_apply]
  haveI : FaithfulSMul (k ⊗[w450000] K0) L := (faithfulSMul_iff_algebraMap_injective _ _).mpr hμ
  haveI : IsFractionRing (k ⊗[w450000] K0) L := IsFractionRing.of_field _ _ w762077
  exact w546630 w450000 k K0 (k ⊗[w450000] K0) L

end

end w439130.w440473.v633830

namespace w439130.w440473

open TensorProduct w439130.w440473.v633830

theorem w974564 (h : w646520) : w420940 := by
  intro k L Λ _ _ _ _ _ τ m s y hK hτ hm s0 H hy
  classical
  have w124573 : ∀ V : ValuationSubring L, ∃ (c : Λ → L) (A : Finset L) (b : Λ → L → L),
      (∀ a, algebraMap k L a ∈ V) → (∀ i, c i ≠ 0 ∧
        (c i)⁻¹ • τ i = ∑ a ∈ A, b i a • (a⁻¹ • KaehlerDifferential.D k L a)) ∧
      (∀ i, ∀ a ∈ A, b i a ∈ V) ∧ s * ∏ i, c i ^ m ∈ V ∧ ∀ j, (s * ∏ i, c i ^ m) * y j ∈ V := by
    intro V
    by_cases hV : ∀ a, algebraMap k L a ∈ V
    · obtain ⟨c, hc, h2, h3⟩ := H V hV
      choose f hf using fun i => Finsupp.mem_span_range_iff_exists_finsupp.mp (hc i).2
      refine ⟨c, Finset.univ.biUnion fun i => (f i).support, fun i a => (f i a : L),
        fun _ => ⟨fun i => ⟨(hc i).1, ?_⟩, fun i a _ => (f i a).2, h2, h3⟩⟩
      rw [← hf i, Finsupp.sum_of_support_subset (f i) (Finset.subset_biUnion_of_mem (fun i => (f i).support) (Finset.mem_univ i))]
      · rfl
      · intro a _
        exact zero_smul _ _
    · exact ⟨1, ∅, 0, fun h => absurd h hV⟩
  choose c A b hd using w124573
  let T : ValuationSubring L → Finset L := fun V => (Finset.univ ×ˢ A V).image (fun p => b V p.1 p.2) ∪
    {s * ∏ i, c V i ^ m} ∪ Finset.univ.image (fun j => (s * ∏ i, c V i ^ m) * y j)
  have hT : ∀ V : ValuationSubring L, (∀ a, algebraMap k L a ∈ V) → ∀ t ∈ T V, t ∈ V := by
    intro V hV t ht
    obtain ⟨-, h2, h3, h4⟩ := hd V hV
    simp only [T, Finset.mem_union, Finset.mem_image, Finset.mem_product, Finset.mem_univ, true_and,
      Finset.mem_singleton] at ht
    rcases ht with (⟨p, hp, rfl⟩ | rfl) | ⟨j, rfl⟩
    exacts [h2 _ _ hp, h3, h4 j]
  obtain ⟨F, w612022, w366791⟩ := w074812 T hT
  obtain ⟨w352017, w537358, -⟩ := w366791 ⊤ fun _ => trivial
  obtain ⟨S0, hS0⟩ := hK
  let X : Finset L := S0 ∪ {s} ∪ Finset.univ.image y ∪ F.biUnion fun W =>
    Finset.univ.image (c W) ∪ A W ∪ (Finset.univ ×ˢ A W).image fun p => b W p.1 p.2
  have hXs : s ∈ X := by simp [X]
  have w178158 : ∀ j, y j ∈ X := fun j => by simp [X]
  have w327966 : ∀ W ∈ F, ∀ i, c W i ∈ X := fun W hW i => by
    simp only [X, Finset.mem_union, Finset.mem_biUnion]
    exact Or.inr ⟨W, hW, by simp⟩
  have w093696 : ∀ W ∈ F, ∀ a ∈ A W, a ∈ X := fun W hW a ha => by
    simp only [X, Finset.mem_union, Finset.mem_biUnion]
    exact Or.inr ⟨W, hW, by simp [ha]⟩
  have w755456 : ∀ W ∈ F, ∀ i, ∀ a ∈ A W, b W i a ∈ X := fun W hW i a ha => by
    simp only [X, Finset.mem_union, Finset.mem_biUnion]
    refine Or.inr ⟨W, hW, Or.inr (Finset.mem_image.mpr ⟨(i, a), by simp [ha], rfl⟩)⟩
  let x : X → L := Subtype.val
  have w229497 : IntermediateField.adjoin k (Set.range x) = ⊤ := by
    rw [Subtype.range_coe_subtype, Finset.setOf_mem, eq_top_iff, ← hS0]
    exact IntermediateField.adjoin.mono _ _ _ (by intro z hz; simp [X, hz])
  obtain ⟨G', hG'⟩ := (IsNoetherian.noetherian (RingHom.ker (MvPolynomial.aeval x : MvPolynomial X k →ₐ[k] L)))
  let w450000 : Subfield k := Subfield.closure (G'.biUnion fun g => g.coeffs : Set k)
  obtain ⟨ι⟩ := w759204 w450000 ((Subfield.cardinalMk_closure_le_max _).trans
    (max_le ((Finset.finite_toSet _).lt_aleph0.le.trans Cardinal.aleph0_le_continuum) Cardinal.aleph0_le_continuum))
  letI : Algebra w450000 ℂ := ι.toAlgebra
  let G : Set (MvPolynomial X w450000) := {g | MvPolynomial.map (algebraMap w450000 k) g ∈ G'}
  have hG : Ideal.span (MvPolynomial.map (algebraMap w450000 k) '' G) =
      RingHom.ker (MvPolynomial.aeval x : MvPolynomial X k →ₐ[k] L) := by
    rw [← hG']
    congr 1
    ext g
    refine ⟨fun ⟨w586492, hg0, e⟩ => e ▸ hg0, fun hg => ?_⟩
    obtain ⟨w586492, rfl⟩ := (MvPolynomial.mem_range_map_iff_coeffs_subset (f := algebraMap w450000 k) (x := g)).mpr fun a ha =>
      ⟨⟨a, Subfield.subset_closure (by simp only [Finset.coe_biUnion]; exact Set.mem_biUnion hg ha)⟩, rfl⟩
    exact ⟨w586492, hg, rfl⟩
  obtain ⟨hμ, w762077⟩ := w931604 x G hG
  set K0 := IntermediateField.adjoin w450000 (Set.range x)
  have w976298 := w066566 hμ (w762077 w229497)
  have hX : ∀ z ∈ X, z ∈ K0 := fun z hz => IntermediateField.subset_adjoin _ _ ⟨⟨z, hz⟩, rfl⟩
  let w289478 : L → K0 := fun z => if hz : z ∈ K0 then ⟨z, hz⟩ else 0
  have hl' : ∀ z ∈ X, algebraMap K0 L (w289478 z) = z := fun z hz => by simp [w289478, hX z hz]
  have w387345 : ∀ (l : K0) (ω : Ω[L⁄k]), l • ω = algebraMap K0 L l • ω := fun l ω => (algebraMap_smul L l ω).symm
  let w479829 : ValuationSubring L → Λ → Ω[K0⁄w450000] := fun W i =>
    ∑ a ∈ A W, w289478 (b W i a) • ((w289478 a)⁻¹ • KaehlerDifferential.D w450000 K0 (w289478 a))
  have w365541 : ∀ W ∈ F, ∀ i, KaehlerDifferential.map w450000 k K0 L (w479829 W i) = (c W i)⁻¹ • τ i := by
    intro W hW i
    rw [((hd W (w612022 W hW)).1 i).2, map_sum]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [map_smul, map_smul, KaehlerDifferential.map_D, w387345, w387345, map_inv₀, hl' _ (w755456 W hW i a ha),
      hl' _ (w093696 W hW a ha)]
  let w416359 : Λ → Ω[K0⁄w450000] := fun i => w289478 (c w352017 i) • w479829 w352017 i
  have w552705 : ∀ i, KaehlerDifferential.map w450000 k K0 L (w416359 i) = τ i := fun i => by
    rw [map_smul, w387345, w365541 w352017 w537358, hl' _ (w327966 w352017 w537358 i), smul_smul,
      mul_inv_cancel₀ ((hd w352017 (w612022 w352017 w537358)).1 i).1, one_smul]
  have w551961 : LinearIndependent K0 w416359 := by
    have : LinearIndependent K0 (KaehlerDifferential.map w450000 k K0 L ∘ w416359) := by
      rw [show (KaehlerDifferential.map w450000 k K0 L ∘ w416359) = τ from funext w552705]
      exact hτ.restrict_scalars' K0
    exact this.of_comp _
  have hFG : (⊤ : IntermediateField w450000 K0).FG := by
    refine ⟨X.image w289478, ?_⟩
    apply IntermediateField.map_injective K0.val
    rw [IntermediateField.adjoin_map, ← AlgHom.fieldRange_eq_map, IntermediateField.fieldRange_val]
    congr 1
    ext z
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, IntermediateField.coe_val]
    constructor
    · rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩
      exact ⟨⟨w, hw⟩, (hl' w hw).symm⟩
    · rintro ⟨⟨w, hw⟩, rfl⟩
      exact ⟨w289478 w, ⟨w, hw, rfl⟩, hl' w hw⟩
  have H0 : ∀ w105420 : ValuationSubring K0, (∀ a, algebraMap w450000 K0 a ∈ w105420) → ∃ c0 : Λ → K0,
      (∀ i, c0 i ≠ 0 ∧ (c0 i)⁻¹ • w416359 i ∈ w435135 w450000 w105420) ∧ w289478 s * ∏ i, c0 i ^ m ∈ w105420 ∧
        ∀ j, (w289478 s * ∏ i, c0 i ^ m) * w289478 (y j) ∈ w105420 := by
    intro w105420 hV0
    obtain ⟨V, w774620, hVc⟩ := w952352 hμ w105420 hV0
    obtain ⟨W, hW, w970608⟩ := w366791 V w774620
    have w904446 : ∀ z : K0, algebraMap K0 L z ∈ V → z ∈ w105420 := fun z hz =>
      hVc ▸ (ValuationSubring.mem_comap.mpr hz)
    obtain ⟨hc, -, -, -⟩ := hd W (w612022 W hW)
    have w022361 : algebraMap K0 L (w289478 s * ∏ i, w289478 (c W i) ^ m) = s * ∏ i, c W i ^ m := by
      rw [map_mul, map_prod]
      simp only [map_pow, hl' _ hXs, hl' _ (w327966 W hW _)]
    refine ⟨fun i => w289478 (c W i), fun i => ⟨?_, ?_⟩, w904446 _ ?_, fun j => w904446 _ ?_⟩
    · intro h0
      have w918091 : w289478 (c W i) = 0 := h0
      apply (hc i).1
      rw [← hl' _ (w327966 W hW i), w918091, map_zero]
    · have : (w289478 (c W i))⁻¹ • w416359 i = w479829 W i := by
        apply w976298
        rw [map_smul, w387345, w552705, w365541 W hW, map_inv₀, hl' _ (w327966 W hW i)]
      rw [this]
      refine Submodule.sum_mem _ fun a ha => ?_
      have w632953 : w289478 (b W i a) ∈ w105420 := w904446 _ (by
        rw [hl' _ (w755456 W hW i a ha)]
        exact w970608 _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_image.mpr ⟨(i, a), Finset.mem_product.mpr ⟨Finset.mem_univ _, ha⟩, rfl⟩))))
      exact Submodule.smul_mem _ (⟨_, w632953⟩ : w105420) (Submodule.subset_span ⟨w289478 a, rfl⟩)
    · rw [w022361]
      exact w970608 _ (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_singleton_self _)))
    · rw [map_mul, w022361, hl' _ (w178158 j)]
      exact w970608 _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩))
  have hy0 : AlgebraicIndependent w450000 (fun j => w289478 (y j)) := by
    refine AlgebraicIndependent.of_comp (IsScalarTower.toAlgHom w450000 K0 L) ?_
    have : (IsScalarTower.toAlgHom w450000 K0 L) ∘ (fun j => w289478 (y j)) = y := funext fun j => hl' _ (w178158 j)
    rw [this]
    exact hy.restrictScalars (algebraMap w450000 k).injective
  have hs0 : w289478 s ≠ 0 := by
    intro h0
    apply s0
    rw [← hl' _ hXs, h0, map_zero]
  exact h w450000 K0 Λ w416359 m (w289478 s) (fun j => w289478 (y j)) hFG w551961 hm hs0 H0 hy0

end w439130.w440473
