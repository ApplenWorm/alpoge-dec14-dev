module
public import P.M84017

@[expose] public section

noncomputable section
namespace w439130.V.w564828.v879065.w400247
open NumberField Module TrivSqZeroExt

theorem w383939 {K : Type} [Field K] [CharZero K] (κ : IntermediateField ℚ K)
    {ι : Type} {x : ι → K} (hx : IsTranscendenceBasis κ x) (v : ι → K) :
    ∃ D : Derivation ℚ K K, (∀ c ∈ κ, D c = 0) ∧ ∀ i, D (x i) = v i := by
  classical
  let w118748 : MvPolynomial ι κ →ₐ[κ] TrivSqZeroExt K K := MvPolynomial.aeval fun i => inl (x i) + inr (v i)
  have h0 : (fstHom κ K K).comp w118748 = MvPolynomial.aeval x :=
    MvPolynomial.algHom_ext fun i => by
      show (w118748 (MvPolynomial.X i)).fst = MvPolynomial.aeval x (MvPolynomial.X i)
      simp only [w118748, MvPolynomial.aeval_X, fst_add, fst_inl, fst_inr, add_zero]
  have w918091 : ∀ p, (w118748 p).fst = MvPolynomial.aeval x p := fun p => by
    rw [← h0]; rfl
  have hunit : ∀ y : nonZeroDivisors (MvPolynomial ι κ), IsUnit (w118748 y) := by
    intro y
    rw [isUnit_iff_isUnit_fst, w918091, isUnit_iff_ne_zero]
    intro h
    exact nonZeroDivisors.coe_ne_zero y (hx.1 (by rw [h, map_zero]))
  let σ1 : FractionRing (MvPolynomial ι κ) →+* TrivSqZeroExt K K :=
    IsLocalization.lift (M := nonZeroDivisors (MvPolynomial ι κ)) (g := w118748.toRingHom) hunit
  have hσ1 : ∀ p, σ1 (algebraMap (MvPolynomial ι κ) (FractionRing (MvPolynomial ι κ)) p) = w118748 p :=
    fun p => IsLocalization.lift_eq _ _
  let : Algebra κ (FractionRing (MvPolynomial ι κ)) := OreLocalization.instAlgebra
  let e : FractionRing (MvPolynomial ι κ) ≃+* IntermediateField.adjoin κ (Set.range x) :=
    hx.1.aevalEquivField.toRingEquiv
  have he : ∀ p, (e (algebraMap (MvPolynomial ι κ) (FractionRing (MvPolynomial ι κ)) p) : K) =
      MvPolynomial.aeval x p := hx.1.aevalEquivField_algebraMap_apply_coe
  let L := IntermediateField.adjoin κ (Set.range x)
  let w653596 : L →+* TrivSqZeroExt K K := σ1.comp e.symm.toRingHom
  have hfst : ∀ l : L, (w653596 l).fst = l := by
    intro l
    obtain ⟨a, rfl⟩ := e.surjective l
    have key : (fstHom ℚ K K).toRingHom.comp σ1 = L.val.toRingHom.comp e.toRingHom := by
      refine IsLocalization.ringHom_ext (nonZeroDivisors (MvPolynomial ι κ)) (RingHom.ext fun p => ?_)
      show (σ1 (algebraMap _ _ p)).fst = ((e (algebraMap _ _ p) : L) : K)
      rw [hσ1, w918091, he]
    show (σ1 (e.symm (e a))).fst = ((e a : L) : K)
    rw [RingEquiv.symm_apply_apply]
    exact RingHom.congr_fun key a
  have w107972 : ∀ (p : MvPolynomial ι κ) (y : K) (hy : y ∈ L), MvPolynomial.aeval x p = y →
      w653596 ⟨y, hy⟩ = w118748 p := by
    intro p y hy hpy
    have : e.symm ⟨y, hy⟩ = algebraMap (MvPolynomial ι κ) (FractionRing (MvPolynomial ι κ)) p := by
      rw [RingEquiv.symm_apply_eq]
      exact Subtype.ext ((he p).trans hpy).symm
    show σ1 (e.symm _) = _
    rw [this, hσ1]
  have : Algebra.IsAlgebraic L K := hx.isAlgebraic_field
  have : Algebra.IsSeparable L K := Algebra.IsAlgebraic.isSeparable_of_perfectField
  have : Algebra.FormallyEtale L K := Algebra.FormallyEtale.of_isSeparable L K
  let : Algebra L (TrivSqZeroExt K K) := w653596.toAlgebra
  let π : TrivSqZeroExt K K →ₐ[L] K :=
    { (fstHom ℚ K K).toRingHom with commutes' := fun l => hfst l }
  have hπ : Function.Surjective π := fun y => ⟨inl y, rfl⟩
  have w441061 : IsNilpotent (RingHom.ker π) := by
    refine ⟨2, ?_⟩
    rw [pow_two, Ideal.zero_eq_bot, eq_bot_iff, Ideal.mul_le]
    intro a ha b hb
    rw [RingHom.mem_ker] at ha hb
    change a.fst = 0 at ha
    change b.fst = 0 at hb
    rw [Ideal.mem_bot]
    ext <;> simp [ha, hb]
  let σ : K →ₐ[L] TrivSqZeroExt K K := Algebra.FormallySmooth.liftOfSurjective (AlgHom.id L K) π hπ w441061
  have hσ : ∀ y, (σ y).fst = y := fun y => Algebra.FormallySmooth.liftOfSurjective_apply _ π hπ w441061 y
  have w519287 : ∀ (y : K) (hy : y ∈ L), σ y = w653596 ⟨y, hy⟩ := fun y hy => σ.commutes ⟨y, hy⟩
  let f : K →+ K :=
    { toFun := fun y => (σ y).snd
      map_zero' := by simp
      map_add' := fun a b => by simp }
  refine ⟨Derivation.mk' f.toRatLinearMap fun a b => ?_, fun c hc => ?_, fun i => ?_⟩
  · simp [f, snd_mul, hσ, smul_eq_mul]
    ring
  · have w916902 : c ∈ L := L.algebraMap_mem ⟨c, hc⟩
    show (σ c).snd = 0
    rw [w519287 c w916902, w107972 (MvPolynomial.C ⟨c, hc⟩) c w916902 (MvPolynomial.aeval_C _ _)]
    simp only [w118748, MvPolynomial.aeval_C]
    rfl
  · have hxL : x i ∈ L := IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩
    show (σ (x i)).snd = v i
    rw [w519287 (x i) hxL, w107972 (MvPolynomial.X i) (x i) hxL (MvPolynomial.aeval_X _ _)]
    simp only [w118748, MvPolynomial.aeval_X, snd_add, snd_inl, snd_inr, zero_add]

theorem w630642 {M L ι : Type} [Field M] [Field L] [CharZero M] [CharZero L] (g : M →+* L)
    (κ' : IntermediateField ℚ M) (κ : IntermediateField ℚ L) (w428092 : ∀ c ∈ κ', g c ∈ κ)
    (w018716 : ∀ c ∈ κ, ∃ c' ∈ κ', g c' = c) {T : ι → M} (hT : AlgebraicIndependent κ' T) :
    AlgebraicIndependent κ (g ∘ T) := by
  let r : κ' →+* κ :=
    { toFun := fun c => ⟨g (c : M), w428092 (c : M) c.2⟩
      map_one' := Subtype.ext (map_one g)
      map_mul' := fun a b => Subtype.ext (map_mul g (a : M) (b : M))
      map_zero' := Subtype.ext (map_zero g)
      map_add' := fun a b => Subtype.ext (map_add g (a : M) (b : M)) }
  have hr : Function.Bijective r :=
    ⟨fun a b h => Subtype.ext (g.injective (congrArg Subtype.val h)), fun c =>
      let ⟨c', hc', h⟩ := w018716 c c.2
      ⟨⟨c', hc'⟩, Subtype.ext h⟩⟩
  let f : κ →+* κ' := (RingEquiv.ofBijective r hr).symm.toRingHom
  have hf : ∀ c, g (f c : M) = (c : L) := fun c =>
    congrArg Subtype.val ((RingEquiv.ofBijective r hr).apply_symm_apply c)
  rw [algebraicIndependent_iff] at hT ⊢
  intro p hp
  have h1 : MvPolynomial.aeval T (p.map f) = 0 := by
    apply g.injective
    rw [map_zero, ← hp]
    simp only [MvPolynomial.aeval_def]
    rw [MvPolynomial.eval₂_map, MvPolynomial.eval₂_comp_left]
    congr 1
    exact RingHom.ext hf
  exact MvPolynomial.map_injective f f.injective (by rw [hT _ h1, map_zero])

theorem v768555 {K K₀ L : Type} [Field K] [Field K₀] [Field L] (J : K₀ →+* L) (ι : K →+* L)
    (h : ∀ p, ∃ q, J q = ι p) : ∃ ι' : K →+* K₀, ∀ p, J (ι' p) = ι p := by
  choose f hf using h
  exact ⟨
    { toFun := f
      map_one' := J.injective (by rw [hf, map_one, map_one])
      map_mul' := fun a b => J.injective (by rw [hf, map_mul, map_mul, hf, hf])
      map_zero' := J.injective (by rw [hf, map_zero, map_zero])
      map_add' := fun a b => J.injective (by rw [hf, map_add, map_add, hf, hf]) }, hf⟩

def w808663 {K₀ K F : Type} [Field K₀] [Field K] [Field F] (J : K₀ →+* K) (z : v294081 K F) : v294081 K₀ F where
  A := z.A.comap J
  φ := z.φ.comp (J.restrict (z.A.comap J) z.A fun _ hx => hx)

theorem w666204 {K₀ K F : Type} [Field K₀] [Field K] [Field F] (J : K₀ →+* K) (z : v294081 K F) (y : K₀) :
    (w808663 J z).val y = z.val (J y) := by
  unfold v294081.val
  by_cases h : J y ∈ z.A
  · rw [dif_pos (show y ∈ (w808663 J z).A from h), dif_pos h]
    rfl
  · rw [dif_neg (show y ∉ (w808663 J z).A from h), dif_neg h]

theorem v767216 {K F : Type} [Field K] [Field F] (z : v294081 K F) : z.val 0 = 0 := by
  unfold v294081.val
  rw [dif_pos z.A.zero_mem]
  exact map_zero z.φ

theorem v422543 {K F : Type} [Field K] [Field F] (z : v294081 K F) {x : K} (hx : x ∈ z.A) (hx' : x⁻¹ ∈ z.A)
    (h0 : x ≠ 0) : z.val x ≠ 0 := by
  intro h
  have h1 : z.φ ⟨x, hx⟩ * z.φ ⟨x⁻¹, hx'⟩ = 1 := by
    rw [← map_mul]
    convert map_one z.φ
    exact Subtype.ext (mul_inv_cancel₀ h0)
  unfold v294081.val at h
  rw [dif_pos hx] at h
  rw [h, zero_mul] at h1
  exact zero_ne_one h1

section w603376
variable {K₀ K₁ : Type} [Field K₀] [CharZero K₀] [Field K₁] [CharZero K₁] [Algebra K₀ K₁]

def w310270 (D : Derivation ℚ K₁ K₁) : Derivation ℚ K₀ K₁ where
  toFun y := D (algebraMap K₀ K₁ y)
  map_add' a b := show D (algebraMap K₀ K₁ (a + b)) = D (algebraMap K₀ K₁ a) + D (algebraMap K₀ K₁ b) by
    rw [map_add, map_add]
  map_smul' q y := show D (algebraMap K₀ K₁ (q • y)) = q • D (algebraMap K₀ K₁ y) by
    rw [map_rat_smul, D.map_smul]
  map_one_eq_zero' := show D (algebraMap K₀ K₁ 1) = 0 by rw [map_one, D.map_one_eq_zero]
  leibniz' a b := show D (algebraMap K₀ K₁ (a * b)) =
      a • D (algebraMap K₀ K₁ b) + b • D (algebraMap K₀ K₁ a) by
    rw [map_mul, D.leibniz, smul_eq_mul, smul_eq_mul, Algebra.smul_def a, Algebra.smul_def b]

def w796802 (D₀ : Derivation ℚ K₀ K₀) : Derivation ℚ K₀ K₁ where
  toFun y := algebraMap K₀ K₁ (D₀ y)
  map_add' a b := show algebraMap K₀ K₁ (D₀ (a + b)) = algebraMap K₀ K₁ (D₀ a) + algebraMap K₀ K₁ (D₀ b) by
    rw [map_add, map_add]
  map_smul' q y := show algebraMap K₀ K₁ (D₀ (q • y)) = q • algebraMap K₀ K₁ (D₀ y) by
    rw [D₀.map_smul, map_rat_smul]
  map_one_eq_zero' := show algebraMap K₀ K₁ (D₀ 1) = 0 by rw [D₀.map_one_eq_zero, map_zero]
  leibniz' a b := show algebraMap K₀ K₁ (D₀ (a * b)) =
      a • algebraMap K₀ K₁ (D₀ b) + b • algebraMap K₀ K₁ (D₀ a) by
    rw [D₀.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, Algebra.smul_def a, Algebra.smul_def b]

def w516077 {ι : Type} [Fintype ι] (E : Derivation ℚ K₀ K₁) (c : ι → K₁) (F : ι → Derivation ℚ K₀ K₁) :
    Derivation ℚ K₀ K₁ where
  toFun y := E y - ∑ i, c i * F i y
  map_add' a b := show E (a + b) - ∑ i, c i * F i (a + b) =
      (E a - ∑ i, c i * F i a) + (E b - ∑ i, c i * F i b) by
    simp only [map_add, mul_add, Finset.sum_add_distrib]
    ring
  map_smul' q y := show E (q • y) - ∑ i, c i * F i (q • y) = q • (E y - ∑ i, c i * F i y) by
    simp only [Derivation.map_smul, smul_sub, Finset.smul_sum, mul_smul_comm]
  map_one_eq_zero' := show E 1 - ∑ i, c i * F i 1 = 0 by simp
  leibniz' a b := show E (a * b) - ∑ i, c i * F i (a * b) =
      a • (E b - ∑ i, c i * F i b) + b • (E a - ∑ i, c i * F i a) by
    simp only [Derivation.leibniz, mul_add, Finset.sum_add_distrib, smul_sub, Finset.smul_sum, mul_smul_comm]
    abel

end w603376

theorem w626183 (ext : w850248.w469660) {K₀ K₁ : Type} [Field K₀] [CharZero K₀] [Field K₁] [CharZero K₁]
    (J : K₀ →+* K₁) (w568087 : IntermediateField ℚ K₀) {s : ℕ} (T₀ : Fin s → K₀) (hT : IsTranscendenceBasis w568087 T₀)
    (D₀ : Fin s → Derivation ℚ K₀ K₀) (w573381 : ∀ l, ∀ c ∈ w568087, D₀ l c = 0)
    (hd : ∀ l m, D₀ l (T₀ m) = if l = m then 1 else 0) (D : Derivation ℚ K₁ K₁) (hD : ∀ c ∈ w568087, D (J c) = 0)
    (y : K₀) : D (J y) = ∑ l, D (J (T₀ l)) * J (D₀ l y) := by
  letI := J.toAlgebra
  let Δ : Derivation ℚ K₀ K₁ :=
    w516077 (w310270 D) (fun l => D (J (T₀ l))) fun l => w796802 (D₀ l)
  have hκ : ∀ c ∈ w568087, Δ c = 0 := fun c hc => show D (J c) - ∑ l, D (J (T₀ l)) * J (D₀ l c) = 0 by
    simp [hD c hc, w573381 _ c hc]
  have hb : ∀ m, Δ (T₀ m) = 0 := fun m => show D (J (T₀ m)) - ∑ l, D (J (T₀ l)) * J (D₀ l (T₀ m)) = 0 by
    simp [hd]
  have h := ext K₀ w568087 K₁ (Fin s) T₀ hT Δ hκ hb
  have hy : D (J y) - ∑ l, D (J (T₀ l)) * J (D₀ l y) = 0 := congrArg (fun d : Derivation ℚ K₀ K₁ => d y) h
  exact sub_eq_zero.mp hy

theorem w209755 {K₁ ι : Type} [Field K₁] [Fintype ι] (c f g : ι → K₁) (a b : K₁) :
    ∑ i, c i * (a * f i + b * g i) = a * ∑ i, c i * f i + b * ∑ i, c i * g i := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem w132068 (ext : w850248.w469660) {K K₁ : Type} [Field K] [CharZero K] [Field K₁] [CharZero K₁]
    [Algebra K K₁] {s : ℕ} (𝒯 : v298554 K K₁ s) (E : Derivation ℚ K₁ K₁)
    (hE : ∀ c ∈ 𝒯.κ, E (algebraMap K K₁ c) = 0) (y : K₁) :
    E y = ∑ a, E (algebraMap K K₁ (𝒯.T a)) * 𝒯.D a y := by
  set c : Fin s → K₁ := fun a => E (algebraMap K K₁ (𝒯.T a))
  let Δ : Derivation ℚ K K₁ := w516077 (w310270 E) c fun a => w310270 (𝒯.D a)
  have hκ : ∀ x ∈ 𝒯.κ, Δ x = 0 := fun x hx =>
    show E (algebraMap K K₁ x) - ∑ a, c a * 𝒯.D a (algebraMap K K₁ x) = 0 by
      simp [hE x hx, 𝒯.vertical _ x hx]
  have hb : ∀ b, Δ (𝒯.T b) = 0 := fun b =>
    show E (algebraMap K K₁ (𝒯.T b)) - ∑ a, c a * 𝒯.D a (algebraMap K K₁ (𝒯.T b)) = 0 by
      simp [𝒯.dual, c]
  have h := ext K 𝒯.κ K₁ (Fin s) 𝒯.T 𝒯.basis Δ hκ hb
  have h1 : ∀ k : K, E (algebraMap K K₁ k) - ∑ a, c a * 𝒯.D a (algebraMap K K₁ k) = 0 := fun k =>
    congrArg (fun d : Derivation ℚ K K₁ => d k) h
  haveI := 𝒯.w363672
  have : Algebra.IsSeparable K K₁ := Algebra.IsAlgebraic.isSeparable_of_perfectField
  have : Algebra.FormallyEtale K K₁ := Algebra.FormallyEtale.of_isSeparable K K₁
  let Δ' : Derivation K K₁ K₁ :=
    { toFun := fun y => E y - ∑ a, c a * 𝒯.D a y
      map_add' := fun a b => show E (a + b) - ∑ i, c i * 𝒯.D i (a + b) =
          (E a - ∑ i, c i * 𝒯.D i a) + (E b - ∑ i, c i * 𝒯.D i b) by
        simp only [map_add, mul_add, Finset.sum_add_distrib]
        ring
      map_smul' := fun k y => show E (k • y) - ∑ i, c i * 𝒯.D i (k • y) = k • (E y - ∑ i, c i * 𝒯.D i y) by
        have e1 : ∑ i, c i * 𝒯.D i (algebraMap K K₁ k * y) = algebraMap K K₁ k * ∑ i, c i * 𝒯.D i y +
            y * ∑ i, c i * 𝒯.D i (algebraMap K K₁ k) := by
          simp only [Derivation.leibniz, smul_eq_mul]
          exact w209755 _ _ _ _ _
        rw [Algebra.smul_def, Algebra.smul_def, e1, E.leibniz, smul_eq_mul, smul_eq_mul]
        linear_combination y * h1 k
      map_one_eq_zero' := show E 1 - ∑ i, c i * 𝒯.D i 1 = 0 by simp
      leibniz' := fun a b => show E (a * b) - ∑ i, c i * 𝒯.D i (a * b) =
          a • (E b - ∑ i, c i * 𝒯.D i b) + b • (E a - ∑ i, c i * 𝒯.D i a) by
        simp only [Derivation.leibniz, smul_eq_mul, w209755]
        ring }
  have hsub : Subsingleton (Derivation K K₁ K₁) :=
    (KaehlerDifferential.linearMapEquivDerivation K K₁).symm.injective.subsingleton
  have hy : E y - ∑ a, c a * 𝒯.D a y = 0 :=
    congrArg (fun d : Derivation K K₁ K₁ => d y) (Subsingleton.elim Δ' 0)
  exact sub_eq_zero.mp hy

theorem w488978 (ext : w850248.w469660) {K K₁ : Type} [Field K] [CharZero K] [Field K₁]
    [CharZero K₁] [Algebra K K₁] {s : ℕ} (𝒯 : v298554 K K₁ s) {n : ℕ} (t : Fin n → K₁)
    (ht : AlgebraicIndependent (𝒯.κ.map (algebraMap K K₁).toRatAlgHom) t) :
    LinearIndependent K₁ (fun k a => 𝒯.D a (t k)) := by
  classical
  obtain ⟨U, hU, hbasis⟩ := exists_isTranscendenceBasis_superset
    (R := 𝒯.κ.map (algebraMap K K₁).toRatAlgHom) (s := Set.range t) ht.to_subtype_range
  rw [Fintype.linearIndependent_iff]
  intro g hg m
  obtain ⟨E, w076856, w960514⟩ := w383939 _ hbasis
    fun u => if (u : K₁) = t m then 1 else 0
  have w553300 : ∀ k, E (t k) = if k = m then 1 else 0 := by
    intro k
    rw [w960514 ⟨t k, hU ⟨k, rfl⟩⟩]
    simp [ht.injective.eq_iff]
  have hcol : ∀ a, ∑ k, g k * 𝒯.D a (t k) = 0 := fun a => by
    simpa [Finset.sum_apply] using congrFun hg a
  have w243264 : ∀ c ∈ 𝒯.κ, E (algebraMap K K₁ c) = 0 := fun c hc =>
    w076856 _ ⟨c, hc, rfl⟩
  calc g m = ∑ k, g k * E (t k) := by simp [w553300]
    _ = ∑ k, g k * ∑ a, E (algebraMap K K₁ (𝒯.T a)) * 𝒯.D a (t k) :=
      Finset.sum_congr rfl fun k _ => by rw [w132068 ext 𝒯 E w243264 (t k)]
    _ = ∑ a, E (algebraMap K K₁ (𝒯.T a)) * ∑ k, g k * 𝒯.D a (t k) := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun k _ => by ring
    _ = 0 := by simp [hcol]

end w439130.V.w564828.v879065.w400247

namespace w439130.V.w564828.v879065
open w351061 w400247

theorem w047040 : w446897 := by
  intro dual ext constants contraction compare P 𝒰 K K₁ _ _ _ _ _ s 𝒯 ι
  classical
  let κ₁ : IntermediateField ℚ K₁ := 𝒯.κ.map (algebraMap K K₁).toRatAlgHom
  let M : Subfield K₁ := Subfield.closure ((κ₁ : Set K₁) ∪ Set.range (ι ∘ P.x))
  haveI : CharZero M := M.subtype.charZero
  let κ' : IntermediateField ℚ M := κ₁.comap M.subtype.toRatAlgHom
  have w812930 : ∀ i, ι (P.x i) ∈ M := fun i => Subfield.subset_closure (Or.inr ⟨i, rfl⟩)
  let w220987 : Fin (P.M + 1) → M := fun i => ⟨ι (P.x i), w812930 i⟩
  let y' : Finset M := Finset.univ.image w220987
  have hs : IntermediateField.adjoin κ' (y' : Set M) = ⊤ := by
    rw [eq_top_iff]
    intro k _
    have hle : M ≤ (IntermediateField.adjoin κ' (y' : Set M)).toSubfield.map M.subtype := by
      show Subfield.closure _ ≤ _
      rw [Subfield.closure_le]
      intro a ha
      rcases ha with ha | ⟨i, rfl⟩
      · exact Subfield.mem_map.mpr ⟨⟨a, Subfield.subset_closure (Or.inl ha)⟩,
          (IntermediateField.adjoin κ' (y' : Set M)).algebraMap_mem
            (⟨⟨a, Subfield.subset_closure (Or.inl ha)⟩, ha⟩ : κ'), rfl⟩
      · exact Subfield.mem_map.mpr ⟨w220987 i, IntermediateField.subset_adjoin κ' _ (by simp [y']), rfl⟩
    obtain ⟨b, hb, w051119⟩ := Subfield.mem_map.mp (hle k.2)
    exact (Subtype.ext w051119 : b = k) ▸ hb
  haveI : Algebra.IsAlgebraic (Algebra.adjoin κ' (y' : Set M)) M := by
    rw [← IntermediateField.isAlgebraic_adjoin_iff_top, hs, Algebra.isAlgebraic_iff_isIntegral]
    exact Algebra.isIntegral_of_surjective IntermediateField.topEquiv.surjective
  obtain ⟨w014643, htS, w012435⟩ := exists_isTranscendenceBasis_subset (R := κ') (y' : Set M)
  haveI : Finite w014643 := ((y'.finite_toSet).subset htS).to_subtype
  let s' := Nat.card w014643
  let T : Fin s' → M := Subtype.val ∘ (Finite.equivFin w014643).symm
  have hT : IsTranscendenceBasis κ' T := w012435.comp_equiv (Finite.equivFin w014643).symm
  have w083031 : ∀ k, ∃ i, w220987 i = T k := fun k => by
    have := htS ((Finite.equivFin w014643).symm k).2
    simp only [y', Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at this
    exact this
  choose w908345 w251034 using w083031
  obtain ⟨K₀, _, _, j, w568087, T₀, y₀, w546330, hfg, w392895, w415066, w403120, w066349⟩ :=
    constants M κ' s' T (Fin (P.M + 1)) w220987 hT
  obtain ⟨D₀, hv₀, hd₀⟩ := dual K₀ w568087 s' T₀ w392895
  let J : K₀ →+* K₁ := M.subtype.comp j
  have w826464 : ∀ c ∈ w568087, ∃ c₀ ∈ 𝒯.κ, algebraMap K K₁ c₀ = J c := fun c hc => by
    obtain ⟨c₀, hc₀, h⟩ := (w066349 c hc : J c ∈ κ₁)
    exact ⟨c₀, hc₀, h⟩
  have w490905 : ∀ a, ∀ c ∈ w568087, 𝒯.D a (J c) = 0 := fun a c hc => by
    obtain ⟨c₀, hc₀, h⟩ := w826464 c hc
    rw [← h]
    exact 𝒯.vertical a c₀ hc₀
  have w911215 : ∀ i, J (y₀ i) = ι (P.x i) := fun i => congrArg M.subtype (congrFun w403120 i)
  have hrange : ∀ p : P.K, ∃ q, J q = ι p := by
    have hle : IntermediateField.adjoin ℚ (Set.range P.x) ≤
        J.toRatAlgHom.fieldRange.comap ι.toRatAlgHom := by
      rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨i, rfl⟩
      show ∃ q, J q = ι (P.x i)
      exact ⟨y₀ i, w911215 i⟩
    intro p
    have hp : p ∈ IntermediateField.adjoin ℚ (Set.range P.x) := by
      rw [P.w501751]
      exact IntermediateField.mem_top
    exact hle hp
  obtain ⟨ι', hι'⟩ := v768555 J ι hrange
  have w861058 : (⊤ : IntermediateField ℚ P.K).FG :=
    ⟨Finset.univ.image P.x, by rw [Finset.coe_image, Finset.coe_univ, Set.image_univ, P.w501751]⟩
  have w029736 : T₀ = ι' ∘ (P.x ∘ w908345) := funext fun k => J.injective (by
    show M.subtype (j (T₀ k)) = J (ι' (P.x (w908345 k)))
    rw [hι']
    exact congrArg M.subtype ((congrFun w415066 k).trans (w251034 k).symm))
  have w463900 : ∀ u : Fin P.n → P.K, w693344 P.w107538 u = P.w965591 u := fun u => by
    unfold w693344 Pair.w965591
    rw [← Matrix.det_transpose]
    rfl
  obtain ⟨ψ, S, G, N, w146114, -, -, hC⟩ : ∃ (ψ : K₀) (S G : Finset K₀) (N : ℕ), (∀ c ∈ S, c ∈ w568087) ∧ S ⊆ G ∧ ψ ∈ G ∧
      ∀ (F : Type) [Field F] (z : v294081 K₀ F), (∀ g ∈ G, g ∈ z.A) → z.val ψ ≠ 0 ∧
        ∀ (w : AbsoluteValue F ℝ) (μ : ℝ), 1 ≤ μ → (∀ c ∈ S, w (z.val c) ≤ μ) → ∀ a, ∃ e : Fin s' → Fin P.n,
          z.val (w693344 D₀ (ι' ∘ 𝒰.u a ∘ e)) ≠ 0 ∧
          w (z.val ψ * z.val (ι' (w693344 P.w107538 (𝒰.u a)))) ≤ N * μ * w (z.val (w693344 D₀ (ι' ∘ 𝒰.u a ∘ e))) ∧
          (IsNonarchimedean w →
            w (z.val ψ * z.val (ι' (w693344 P.w107538 (𝒰.u a)))) ≤ μ * w (z.val (w693344 D₀ (ι' ∘ 𝒰.u a ∘ e)))) :=
    contraction ⟨K₀, w568087, w546330, hfg, s', T₀, w392895, D₀, hv₀, hd₀⟩ P.K w861058 ι' P.n P.w107538 (P.x ∘ w908345) w029736 𝒰.B 𝒰.u
      𝒰.ne_zero fun a => by rw [w463900]; exact 𝒰.w258796 a
  let t : Fin s' → K₁ := fun k => J (T₀ k)
  let B' := {p : 𝒰.B × (Fin s' → Fin P.n) // w693344 D₀ (ι' ∘ 𝒰.u p.1 ∘ p.2) ≠ 0}
  let v : B' → Fin s' → K₀ := fun p k => ι' (𝒰.u p.1.1 (p.1.2 k))
  let w173687 : B' → Fin s' → K₁ := fun p k => ι (𝒰.u p.1.1 (p.1.2 k))
  let A : B' → Matrix (Fin s') (Fin s') K₁ := fun p => J.mapMatrix (Matrix.of fun l k => D₀ l (v p k) / v p k)
  let pre : K₀ → K := fun c => if h : ∃ c₀ ∈ 𝒯.κ, algebraMap K K₁ c₀ = J c then h.choose else 0
  let w742395 : Finset K := S.image pre
  let w517287 : Finset K₁ := G.image J ∪ (Finset.univ.image fun β => ι (P.w965591 (𝒰.u β))) ∪
    (Finset.univ.image fun β => (ι (P.w965591 (𝒰.u β)))⁻¹) ∪
    (Finset.univ.image fun q : 𝒰.B × Fin P.n => ι (𝒰.u q.1 q.2)) ∪
    (Finset.univ.image fun q : 𝒰.B × Fin P.n => (ι (𝒰.u q.1 q.2))⁻¹)
  refine ⟨s', B', inferInstance, t, w173687, A, w742395, w517287, N, ?_, ?_, ?_, ?_⟩
  ·
    apply w488978 ext 𝒯 t
    have h := w630642 M.subtype κ' κ₁ (fun c hc => hc)
      (fun c hc => ⟨⟨c, Subfield.subset_closure (Or.inl hc)⟩, hc, rfl⟩) hT.1
    have ht : t = M.subtype ∘ T := funext fun k => congrArg M.subtype (congrFun w415066 k)
    rw [ht]
    exact h
  ·
    intro β
    refine ⟨?_, fun k => ⟨(map_ne_zero ι).mpr (𝒰.ne_zero _ _), fun a => ?_⟩⟩
    · show (J.mapMatrix _).det ≠ 0
      rw [← RingHom.map_det]
      exact (map_ne_zero J).mpr β.2
    · have hu : w173687 β k = J (v β k) := (hι' _).symm
      rw [hu, w626183 ext J w568087 T₀ w392895 D₀ hv₀ hd₀ (𝒯.D a) (w490905 a) (v β k), Finset.sum_div]
      refine Finset.sum_congr rfl fun l _ => ?_
      show _ = 𝒯.D a (J (T₀ l)) * J (D₀ l (v β k) / v β k)
      rw [map_div₀, mul_div_assoc]
  ·
    intro c hc
    obtain ⟨c', -, rfl⟩ := Finset.mem_image.mp hc
    simp only [pre]
    split_ifs with h
    · exact h.choose_spec.1
    · exact 𝒯.κ.zero_mem
  ·
    intro F _ _ z hz a b
    have w338755 : ∀ g ∈ G, g ∈ (w808663 J z).A := fun g hg => hz _ (Finset.mem_union_left _
      (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image_of_mem J hg)))))
    obtain ⟨hψ, w137697⟩ := hC F (w808663 J z) w338755
    have w107972 : ∀ y, (w808663 J z).val y = z.val (J y) := w666204 J z
    have hj : ∀ β, z.val (ι (P.w965591 (𝒰.u β))) ≠ 0 := fun β =>
      v422543 z (hz _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ β)))))))
        (hz _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ β))))))
        ((map_ne_zero ι).mpr (𝒰.w258796 β))
    have hu : ∀ β i, z.val (ι (𝒰.u β i)) ≠ 0 := fun β i =>
      v422543 z (hz _ (Finset.mem_union_left _
          (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ (β, i))))))
        (hz _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ (β, i)))))
        ((map_ne_zero ι).mpr (𝒰.ne_zero β i))
    have hpre : ∀ c ∈ S, algebraMap K K₁ (pre c) = J c := fun c hc => by
      have h : ∃ c₀ ∈ 𝒯.κ, algebraMap K K₁ c₀ = J c := w826464 c (w146114 c hc)
      simp only [pre, dif_pos h]
      exact h.choose_spec.2
    obtain ⟨a', b', hab⟩ := compare F 𝒰.B B' (Fin P.n) (Fin s') w742395
      (fun β => z.val (ι (P.w965591 (𝒰.u β)))) (fun β i => z.val (ι (𝒰.u β i)))
      (fun β => z.val (A β).det) (fun β k => z.val (w173687 β k)) (fun c : w742395 => z.val (algebraMap K K₁ (c : K)))
      ((w808663 J z).val ψ) N hψ hj hu (by
        intro w μ hμ hy β
        have hS : ∀ c ∈ S, w ((w808663 J z).val c) ≤ μ := fun c hc => by
          rw [w107972, ← hpre c hc]
          exact hy ⟨pre c, Finset.mem_image_of_mem pre hc⟩
        obtain ⟨e, he0, he1, w441559⟩ := w137697 w μ hμ hS β
        have w713276 : w693344 D₀ (ι' ∘ 𝒰.u β ∘ e) ≠ 0 := fun h0 => he0 (by rw [h0, v767216])
        have w083319 : (w808663 J z).val (ι' (w693344 P.w107538 (𝒰.u β))) = z.val (ι (P.w965591 (𝒰.u β))) := by
          rw [w107972, hι', w463900]
        have w557112 : (w808663 J z).val (w693344 D₀ (ι' ∘ 𝒰.u β ∘ e)) = z.val (A ⟨(β, e), w713276⟩).det := by
          rw [w107972]
          exact congrArg z.val (RingHom.map_det J _)
        refine ⟨⟨(β, e), w713276⟩, fun i' => ⟨e i', rfl⟩, ?_, fun hw => ?_⟩
        · have h1 := he1
          rw [w083319, w557112] at h1
          exact h1
        · have h2 := w441559 hw
          rw [w083319, w557112] at h2
          exact h2) a b
    refine ⟨a', b', hab.trans_eq ?_⟩
    rw [Finset.sum_coe_sort w742395 fun c => ht (z.val (algebraMap K K₁ c))]

end w439130.V.w564828.v879065
