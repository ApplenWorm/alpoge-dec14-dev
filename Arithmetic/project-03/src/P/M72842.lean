module
public import P.M00119

@[expose] public section

noncomputable section
namespace w439130.w611278.w681870.w421552
open NumberField TensorProduct

lemma w068922 {A R B : Type} [CommRing A] [CommRing R] [CommRing B] [Algebra A R] [Algebra A B]
    (M : Submonoid A) [IsLocalization M R] (t : R ⊗[A] B) :
    ∃ (m : M) (b : B), t = IsLocalization.mk' R (1 : A) m ⊗ₜ[A] b := by
  induction t using TensorProduct.induction_on with
  | zero => exact ⟨1, 0, by simp⟩
  | tmul c b =>
    obtain ⟨⟨a, m⟩, rfl⟩ := IsLocalization.mk'_surjective M c
    refine ⟨m, a • b, ?_⟩
    rw [← TensorProduct.smul_tmul]
    congr 1
    show IsLocalization.mk' R a m = _
    rw [IsLocalization.smul_mk', mul_one]
  | add t u ht hu =>
    obtain ⟨m, b, rfl⟩ := ht
    obtain ⟨n, b', rfl⟩ := hu
    refine ⟨m * n, (n : A) • b + (m : A) • b', ?_⟩
    rw [TensorProduct.tmul_add, ← TensorProduct.smul_tmul, ← TensorProduct.smul_tmul,
      IsLocalization.smul_mk', IsLocalization.smul_mk', mul_one, mul_one]
    congr 2 <;> rw [IsLocalization.mk'_eq_iff_eq] <;> simp [mul_comm]

variable {L K : Type} [Field L] [NumberField L] [Field K] [Algebra L K]

private lemma w116001 {O : Subalgebra (𝓞 L) K} (hO : w605109 L O)
    (hL : ∃ c : L, algebraMap L K c ∉ O) (x : K) : ∃ c : L, c ≠ 0 ∧ algebraMap L K c * x ∈ O := by
  haveI := w723308 hO
  haveI := hO.2.1
  haveI : IsNoetherianRing O := Algebra.EssFiniteType.isNoetherianRing (𝓞 L) O
  obtain ⟨c₀, hc₀⟩ := hL
  have w654677 : c₀ ≠ 0 := by rintro rfl; exact hc₀ (by simpa using O.zero_mem)
  have w713276 : algebraMap L K c₀ ≠ 0 := (map_ne_zero _).mpr w654677
  have ha : algebraMap L K c₀⁻¹ ∈ O := by
    rcases hO.1 (algebraMap L K c₀) with h | h
    · exact absurd h hc₀
    · simpa [map_inv₀] using h
  let a : O := ⟨_, ha⟩
  have hau : ¬ IsUnit a := by
    intro h
    obtain ⟨b, hb⟩ := isUnit_iff_exists_inv.mp h
    have hb' : (algebraMap L K c₀)⁻¹ * (b : K) = 1 := by
      simpa [a, map_inv₀] using congrArg Subtype.val hb
    exact hc₀ (by rw [(inv_mul_eq_one₀ w713276).mp hb']; exact b.2)
  by_cases hx : x ∈ O
  · exact ⟨1, one_ne_zero, by simpa using hx⟩
  by_contra H
  push_neg at H
  have hx0 : x ≠ 0 := by rintro rfl; exact hx O.zero_mem
  have hxi : x⁻¹ ∈ O := (hO.1 x).resolve_left hx
  let y : O := ⟨_, hxi⟩
  have hI : Ideal.span {a} ≠ ⊤ := by rwa [Ne, Ideal.span_singleton_eq_top]
  have hy : y ∈ ⨅ i : ℕ, Ideal.span {a} ^ i := by
    refine Ideal.mem_iInf.mpr fun n => ?_
    rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton']
    have hn : algebraMap L K (c₀⁻¹ ^ n) * x ∉ O := H _ (pow_ne_zero _ (inv_ne_zero w654677))
    have hw : (algebraMap L K (c₀⁻¹ ^ n) * x)⁻¹ ∈ O := (hO.1 _).resolve_left hn
    refine ⟨⟨_, hw⟩, Subtype.ext ?_⟩
    simp only [a, y, Subalgebra.coe_mul, SubmonoidClass.coe_pow, map_pow, map_inv₀, mul_inv_rev, inv_pow]
    field_simp
  rw [Ideal.iInf_pow_eq_bot_of_isLocalRing _ hI] at hy
  exact hx0 (inv_eq_zero.mp (congrArg Subtype.val ((Submodule.mem_bot _).mp hy)))

private lemma w486750 {O : Subalgebra (𝓞 L) K} (hO : w605109 L O) (G : Finset O) :
    ∃ (B : Type) (_ : CommRing B) (_ : Algebra (𝓞 L) B) (g : B →ₐ[𝓞 L] O), Algebra.Smooth (𝓞 L) B ∧
      Function.Injective g ∧ ∀ x ∈ G, x ∈ g.range := by
  classical
  haveI := w723308 hO
  haveI := hO.2.1
  haveI := hO.2.2
  obtain ⟨σ, hσ⟩ := (Algebra.essFiniteType_iff (𝓞 L) O).mp hO.2.1
  let B₀ := Algebra.adjoin (𝓞 L) ((σ ∪ G : Finset O) : Set O)
  have hσ' : ∀ s : O, ∃ t ∈ B₀, IsUnit t ∧ s * t ∈ B₀ := fun s => by
    obtain ⟨t, ht, hu, hst⟩ := hσ s
    exact ⟨t, Algebra.adjoin_mono (by simp) ht, hu, Algebra.adjoin_mono (by simp) hst⟩
  haveI hloc := (Algebra.essFiniteType_cond_iff (𝓞 L) O (σ ∪ G)).mpr hσ'
  let q := (IsLocalRing.maximalIdeal O).comap (algebraMap B₀ O)
  have hM : (IsUnit.submonoid O).comap (algebraMap B₀ O) = q.primeCompl := by
    ext x
    simp [q, Ideal.primeCompl, IsUnit.mem_submonoid_iff]
  haveI : IsLocalization.AtPrime O q := by
    show IsLocalization q.primeCompl O
    rw [← hM]
    exact hloc
  let e : Localization.AtPrime q ≃ₐ[𝓞 L] O :=
    (IsLocalization.algEquiv q.primeCompl (Localization.AtPrime q) O).restrictScalars (𝓞 L)
  haveI : Algebra.IsSmoothAt (𝓞 L) q := Algebra.FormallySmooth.of_equiv e.symm
  haveI : Algebra.FiniteType (𝓞 L) B₀ := ⟨(Subalgebra.fg_top B₀).mpr ⟨_, rfl⟩⟩
  haveI : Algebra.FinitePresentation (𝓞 L) B₀ := Algebra.FinitePresentation.of_finiteType.mp inferInstance
  obtain ⟨f, hf, w387345⟩ := Algebra.IsSmoothAt.exists_notMem_smooth (𝓞 L) q
  have hfu : IsUnit (algebraMap B₀ O f) := by
    by_contra h
    exact hf ((IsLocalRing.mem_maximalIdeal _).mpr h)
  have w029106 : f ≠ 0 := by rintro rfl; exact hf q.zero_mem
  let g₀ : Localization.Away f →+* O := IsLocalization.Away.lift f hfu
  have hg₀ : ∀ b : B₀, g₀ (algebraMap B₀ _ b) = algebraMap B₀ O b := fun b => IsLocalization.lift_eq _ b
  have hcomm : ∀ r : 𝓞 L, g₀ (algebraMap (𝓞 L) (Localization.Away f) r) = algebraMap (𝓞 L) O r := fun r => by
    rw [IsScalarTower.algebraMap_apply (𝓞 L) B₀ (Localization.Away f), hg₀,
      ← IsScalarTower.algebraMap_apply]
  refine ⟨Localization.Away f, inferInstance, inferInstance, AlgHom.mk g₀ hcomm, w387345, ?_, ?_⟩
  · change Function.Injective g₀
    refine (IsLocalization.lift_injective_iff _).mpr fun x y => ?_
    have hinj : Function.Injective (algebraMap B₀ (Localization.Away f)) :=
      IsLocalization.injective _ (powers_le_nonZeroDivisors_of_noZeroDivisors w029106)
    exact ⟨fun h => congrArg _ (hinj h), fun h => congrArg _ (Subtype.val_injective h)⟩
  · intro x hx
    exact ⟨algebraMap B₀ _ ⟨x, Algebra.subset_adjoin (by simp [hx])⟩, hg₀ _⟩

public theorem w792803 : w074891 := by
  classical
  intro L R K _ _ _ _ _ _ S _ _ _ O hO hR hL F
  choose c hc0 w515693 using w116001 hO hL
  obtain ⟨B₁, _, _, g, w387345, hinj, hG⟩ :=
    w486750 hO (F.attach.image fun x => (⟨_, w515693 x.1⟩ : O))
  have hc₁ : ∀ r : 𝓞 L, ((algebraMap L K).comp (algebraMap R L)) (algebraMap (𝓞 L) R r) = algebraMap (𝓞 L) K r :=
    fun r => by
      rw [RingHom.comp_apply, ← IsScalarTower.algebraMap_apply (𝓞 L) R L,
        ← IsScalarTower.algebraMap_apply (𝓞 L) L K]
  let f₁ : R →ₐ[𝓞 L] K := AlgHom.mk ((algebraMap L K).comp (algebraMap R L)) hc₁
  let f₂ : B₁ →ₐ[𝓞 L] K := O.val.comp g
  let ι : R ⊗[𝓞 L] B₁ →+* K := (Algebra.TensorProduct.productMap f₁ f₂).toRingHom
  have hι : ∀ (r : R) (b : B₁), ι (r ⊗ₜ[𝓞 L] b) = algebraMap L K (algebraMap R L r) * (g b : K) := fun r b => by
    simp [ι, f₁, f₂]
  refine ⟨R ⊗[𝓞 L] B₁, inferInstance, inferInstance, ι, inferInstance, ?_, fun r => ?_, fun t => ?_, fun x hx => ?_⟩
  · rw [injective_iff_map_eq_zero]
    intro t ht
    obtain ⟨m, b, rfl⟩ := w068922 S t
    rw [hι] at ht
    have hu : algebraMap L K (algebraMap R L (IsLocalization.mk' R (1 : 𝓞 L) m)) ≠ 0 :=
by
        have h1 := IsLocalization.mk'_spec R (1 : 𝓞 L) m
        intro h0
        have h2 := congrArg (fun z => algebraMap L K (algebraMap R L z)) h1
        simp only [map_mul, h0, zero_mul, map_one] at h2
        exact zero_ne_one h2
    have hb : (g b : K) = 0 := (mul_eq_zero.mp ht).resolve_left hu
    have : b = 0 := hinj (Subtype.val_injective (by simpa using hb))
    rw [this, TensorProduct.tmul_zero]
  · change ι (r ⊗ₜ[𝓞 L] 1) = _
    rw [hι, map_one, OneMemClass.coe_one, mul_one]
  · induction t using TensorProduct.induction_on with
    | zero => simpa using O.zero_mem
    | tmul r b => rw [hι]; exact O.mul_mem (hR r) (g b).2
    | add t u ht hu => rw [map_add]; exact O.add_mem ht hu
  · obtain ⟨b, hb⟩ := hG _ (Finset.mem_image_of_mem _ (Finset.mem_attach _ ⟨x, hx⟩))
    refine ⟨c x, hc0 x, 1 ⊗ₜ[𝓞 L] b, ?_⟩
    rw [hι, map_one, map_one, one_mul, show g b = _ from hb]

end w439130.w611278.w681870.w421552
