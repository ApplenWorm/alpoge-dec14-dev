import Mathlib

noncomputable section

namespace w439130.w705092.w541206.v476208.w438592.v911848.w960431

variable {L A : Type} [Field L] [CommRing A] [IsDomain A] [Algebra L A]

private theorem w985127 (χ : A →ₐ[L] L) (h : RingHom.ker χ = ⊥) : IsField A := by
  have hinj : Function.Injective χ := (RingHom.injective_iff_ker_eq_bot (χ : A →+* L)).2 h
  have heq : ∀ a : A, a = algebraMap L A (χ a) := fun a => hinj (by simp)
  refine ⟨⟨0, 1, zero_ne_one⟩, mul_comm, fun {a} ha => ⟨algebraMap L A (χ a)⁻¹, ?_⟩⟩
  have hχ : χ a ≠ 0 := fun h0 => ha (hinj (by rw [h0, map_zero]))
  calc a * algebraMap L A (χ a)⁻¹ = algebraMap L A (χ a) * algebraMap L A (χ a)⁻¹ := by rw [← heq a]
    _ = 1 := by rw [← map_mul, mul_inv_cancel₀ hχ, map_one]

omit [IsDomain A] in
theorem w479472
    (hfin : ∀ x : A, x ≠ 0 → Module.Finite L (A ⧸ Ideal.span {x})) : Ring.DimensionLEOne A := by
  refine ⟨fun {p} hp0 hp => ?_⟩
  obtain ⟨x, hxp, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hp0
  have := hfin x hx0
  have hle : Ideal.span {x} ≤ p := (Ideal.span_singleton_le_iff_mem _).2 hxp
  have : Module.Finite L (A ⧸ p) :=
    Module.Finite.of_surjective (Ideal.Quotient.factorₐ L hle).toLinearMap
      (Ideal.Quotient.factor_surjective hle)
  have hf : IsField (A ⧸ p) :=
    (Algebra.IsIntegral.isField_iff_isField (algebraMap L (A ⧸ p)).injective).1 (Field.toIsField L)
  exact Ideal.Quotient.maximal_of_isField p hf

theorem w770596 [IsAlgClosed L]
    (hfin : ∀ x : A, x ≠ 0 → Module.Finite L (A ⧸ Ideal.span {x})) (w581550 : ¬ IsField A)
    (m : Ideal A) [m.IsMaximal] : ∃ χ : A →ₐ[L] L, RingHom.ker χ = m := by
  have hm0 : m ≠ ⊥ := by
    rintro rfl
    exact w581550 (Ring.isField_iff_maximal_bot.2 inferInstance)
  have hprime : m.IsPrime := Ideal.IsMaximal.isPrime inferInstance
  have := (w479472 hfin)
  obtain ⟨x, hxm, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hm0
  have := hfin x hx0
  have hle : Ideal.span {x} ≤ m := (Ideal.span_singleton_le_iff_mem _).2 hxm
  have : Module.Finite L (A ⧸ m) :=
    Module.Finite.of_surjective (Ideal.Quotient.factorₐ L hle).toLinearMap
      (Ideal.Quotient.factor_surjective hle)
  have hbij : Function.Bijective (algebraMap L (A ⧸ m)) :=
    IsAlgClosed.algebraMap_bijective_of_isIntegral
  let e : L ≃ₐ[L] A ⧸ m := AlgEquiv.ofBijective (Algebra.ofId L (A ⧸ m)) hbij
  refine ⟨(e.symm : A ⧸ m →ₐ[L] L).comp (Ideal.Quotient.mkₐ L m), ?_⟩
  ext a
  simp only [RingHom.mem_ker, AlgHom.coe_comp, Function.comp_apply, Ideal.Quotient.mkₐ_eq_mk]
  change e.symm (Ideal.Quotient.mk m a) = 0 ↔ a ∈ m
  rw [map_eq_zero_iff _ e.symm.injective, Ideal.Quotient.eq_zero_iff_mem]

theorem w409916 [IsNoetherianRing A] (w581550 : ¬ IsField A) (χ : A →ₐ[L] L) :
    ¬ RingHom.ker χ ≤ RingHom.ker χ ^ 2 := by
  intro h
  have w759487 : IsIdempotentElem (RingHom.ker χ) := by
    show RingHom.ker χ * RingHom.ker χ = RingHom.ker χ
    rw [← pow_two]
    exact le_antisymm (Ideal.pow_le_self two_ne_zero) h
  obtain ⟨e, he, w441061⟩ := (Ideal.isIdempotentElem_iff_of_fg _ (IsNoetherian.noetherian _)).1 w759487
  rcases IsIdempotentElem.iff_eq_zero_or_one.1 he with rfl | rfl
  · refine w581550 (w985127 χ ?_)
    rw [w441061]
    exact Ideal.span_singleton_eq_bot.2 rfl
  · have h1 : (1 : A) ∈ RingHom.ker χ := by
      rw [w441061]
      exact Submodule.mem_span_singleton_self 1
    rw [RingHom.mem_ker, map_one] at h1
    exact one_ne_zero h1

theorem w856501 [IsAlgClosed L] [IsNoetherianRing A]
    (hfin : ∀ x : A, x ≠ 0 → Module.Finite L (A ⧸ Ideal.span {x})) (w581550 : ¬ IsField A) :
    IsIntegrallyClosed A ↔ ∀ χ : A →ₐ[L] L, ∃ y ∈ RingHom.ker χ,
      RingHom.ker χ ≤ Ideal.span {y} ⊔ RingHom.ker χ ^ 2 := by
  have := w479472 hfin
  constructor
  · intro hic χ
    have : IsDedekindDomain A :=
      (isDedekindDomain_iff A (FractionRing A)).2 ⟨inferInstance, inferInstance, inferInstance,
        fun hx => (isIntegrallyClosed_iff (FractionRing A)).1 hic hx⟩
    have hm0 : RingHom.ker χ ≠ ⊥ := fun h => w581550 (w985127 χ h)
    have hmp : (RingHom.ker χ).IsPrime := RingHom.ker_isPrime _
    obtain ⟨y, w895458, hy2⟩ := SetLike.not_le_iff_exists.1 (w409916 w581550 χ)
    refine ⟨y, w895458, ?_⟩
    have hdvd : Ideal.span {y} ⊔ RingHom.ker χ ^ 2 ∣ RingHom.ker χ ^ 2 := Ideal.dvd_iff_le.2 le_sup_right
    obtain ⟨i, hi, w812489⟩ := (dvd_prime_pow (Ideal.prime_of_isPrime hm0 hmp) 2).1 hdvd
    rw [associated_iff_eq] at w812489
    have hle : Ideal.span {y} ⊔ RingHom.ker χ ^ 2 ≤ RingHom.ker χ :=
      sup_le ((Ideal.span_singleton_le_iff_mem _).2 w895458) (Ideal.pow_le_self two_ne_zero)
    interval_cases i
    · rw [w812489, pow_zero, Ideal.one_eq_top, top_le_iff] at hle
      exact absurd hle hmp.ne_top
    · rw [w812489, pow_one]
    · exact absurd (w812489 ▸ Ideal.mem_sup_left (Ideal.mem_span_singleton_self y)) hy2
  · intro h
    have : IsDedekindDomain A := by
      refine isDedekindDomain_iff_isDiscreteValuationRing_atPrime.2 ⟨inferInstance, fun P hP0 hP => ?_⟩
      have : P.IsMaximal := Ring.DimensionLEOne.maximalOfPrime hP0 hP
      obtain ⟨χ, hχ⟩ := w770596 hfin w581550 P
      obtain ⟨y, w883883, hle⟩ := h χ
      rw [hχ] at w883883 hle
      have hinj : Function.Injective (algebraMap A (Localization.AtPrime P)) :=
        IsLocalization.injective (Localization.AtPrime P) (Ideal.primeCompl_le_nonZeroDivisors P)
      have hM : P.map (algebraMap A (Localization.AtPrime P)) =
          IsLocalRing.maximalIdeal (Localization.AtPrime P) := Localization.AtPrime.map_eq_maximalIdeal
      have w291282 : ¬ IsField (Localization.AtPrime P) := by
        rw [IsLocalRing.isField_iff_maximalIdeal_eq, ← hM]
        intro h0
        exact hP0 ((Ideal.map_eq_bot_iff_of_injective hinj).1 h0)
      refine ((IsDiscreteValuationRing.TFAE (Localization.AtPrime P) w291282).out 1 5).2 ?_
      refine ⟨⟨algebraMap A (Localization.AtPrime P) y, le_antisymm ?_ ?_⟩⟩
      · have hfg : (IsLocalRing.maximalIdeal (Localization.AtPrime P)).FG := IsNoetherian.noetherian _
        refine Submodule.le_of_le_smul_of_le_jacobson_bot hfg (IsLocalRing.maximalIdeal_le_jacobson ⊥) ?_
        rw [Ideal.smul_eq_mul, ← pow_two, ← hM, ← Ideal.map_pow]
        calc P.map (algebraMap A (Localization.AtPrime P))
            ≤ (Ideal.span {y} ⊔ P ^ 2).map (algebraMap A (Localization.AtPrime P)) := Ideal.map_mono hle
          _ = _ := by rw [Ideal.map_sup, Ideal.map_span, Set.image_singleton]
      · rw [Submodule.span_le, Set.singleton_subset_iff, ← hM]
        exact Ideal.mem_map_of_mem _ w883883
    infer_instance

omit [IsDomain A] in
theorem w124754 (x : A) (a : ℕ) [Module.Finite L (A ⧸ Ideal.span {x})]
    (h : Module.finrank L (A ⧸ Ideal.span {x}) ≤ a) : {χ : A →ₐ[L] L | χ x = 0}.encard ≤ a := by
  have w307406 : ∀ χ : A →ₐ[L] L, χ x = 0 → ∀ b ∈ Ideal.span {x}, χ b = 0 := by
    intro χ hχ b hb
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 hb
    rw [map_mul, hχ, mul_zero]
  let F : {χ : A →ₐ[L] L | χ x = 0} → (A ⧸ Ideal.span {x} →ₐ[L] L) :=
    fun χ => Ideal.Quotient.liftₐ _ χ.1 (w307406 χ.1 χ.2)
  have hF : Function.Injective F := by
    intro χ ψ w434349
    apply Subtype.ext
    ext b
    have := congrArg (fun φ : A ⧸ Ideal.span {x} →ₐ[L] L => φ (Ideal.Quotient.mk _ b)) w434349
    exact this
  have hli := (linearIndependent_algHom_toLinearMap L (A ⧸ Ideal.span {x}) L).comp F hF
  have : Finite {χ : A →ₐ[L] L | χ x = 0} := hli.finite_of_isNoetherian
  have := Fintype.ofFinite {χ : A →ₐ[L] L | χ x = 0}
  have hcard := hli.fintype_card_le_finrank
  rw [show Module.finrank L (A ⧸ Ideal.span {x} →ₗ[L] L) = Module.finrank L (A ⧸ Ideal.span {x}) from
    Subspace.dual_finrank_eq] at hcard
  rw [Set.encard_eq_coe_toFinset_card, Set.toFinset_card]
  exact_mod_cast hcard.trans h

end w439130.w705092.w541206.v476208.w438592.v911848.w960431
