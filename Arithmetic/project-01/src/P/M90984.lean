module
public import P.M09743

@[expose] public section

noncomputable section

namespace w439130.w611278.w681870.w398652

open NumberField IsDedekindDomain

theorem w782631 (hF : w422152) (hA : w637351) (hV : w372751)
    (hW : w622337) (hI : w746348) : w398652 := by
  intro L K _ _ _ _ g w O T hO L' K' _ _ _ _ _ _ w' hc hw
  obtain ⟨⟨w107972, w386174, w875129⟩, w448920, hmem, hindep, w477261⟩ := hO
  set A := Algebra.adjoin (𝓞 L') (algebraMap K K' '' (O : Set K)) with w948971
  obtain ⟨w598020, w403977, w346887⟩ := hA L K L' K' w w' O w875129 w386174 w448920 hc hw
  have hinj : Function.Injective (algebraMap (𝓞 L') K') := by
    rw [IsScalarTower.algebraMap_eq (𝓞 L') L' K']
    exact (algebraMap L' K').injective.comp (FaithfulSMul.algebraMap_injective _ _)
  obtain ⟨P, hP, hPQ, w081837⟩ :=
    hV hF (𝓞 L') K' A w'.asIdeal hinj w'.isMaximal w'.ne_bot
      (Ideal.finiteQuotientOfFreeOfNeBot w'.asIdeal w'.ne_bot) w598020 w403977 w346887
  have hunit : ∀ y : P.primeCompl, IsUnit (A.val y) := fun y => by
    refine isUnit_iff_ne_zero.mpr fun h => y.2 ?_
    rw [show (y : A) = 0 from Subtype.ext h]
    exact P.zero_mem
  let ι : Localization.AtPrime P →ₐ[𝓞 L'] K' := IsLocalization.liftAlgHom (M := P.primeCompl) hunit
  have hι : ∀ a : A, ι (algebraMap A _ a) = a := fun a => IsLocalization.lift_eq hunit a
  have w160328 : ∀ (a : A) (s : P.primeCompl), ι (IsLocalization.mk' _ a s) = (a : K') / (s : K') := by
    intro a s
    have hs : ((s : A) : K') ≠ 0 := (hunit s).ne_zero
    have h := congrArg ι (IsLocalization.mk'_spec (Localization.AtPrime P) a s)
    rw [map_mul, hι, hι] at h
    exact eq_div_of_mul_eq hs h
  have w337739 : Function.Injective ι := by
    rw [injective_iff_map_eq_zero ι]
    intro x hx
    obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective P.primeCompl x
    dsimp only at hx ⊢
    rw [w160328, div_eq_zero_iff] at hx
    rcases hx with h | h
    · rw [show a = 0 from Subtype.ext h, IsLocalization.mk'_zero]
    · exact absurd h (hunit s).ne_zero
  have w309377 : ∀ x ∈ A, x ∈ ι.range := fun x hx => (AlgHom.mem_range ι).mpr ⟨algebraMap A _ ⟨x, hx⟩, hι _⟩
  have hφA : ∀ x ∈ O, algebraMap K K' x ∈ A := fun x hx => Algebra.subset_adjoin ⟨x, hx, rfl⟩
  have w005232 : Subfield.closure (A : Set K') = ⊤ := by
    rw [eq_top_iff, ← hc.2.2, Subfield.closure_le]
    rintro _ (⟨l, rfl⟩ | ⟨k, rfl⟩)
    · obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 L') l
      rw [map_div₀]
      refine Subfield.div_mem _ (Subfield.subset_closure ?_) (Subfield.subset_closure ?_) <;>
        rw [← IsScalarTower.algebraMap_apply] <;> exact A.algebraMap_mem _
    · rcases w107972 k with hk | hk
      · exact Subfield.subset_closure (hφA k hk)
      · rw [← inv_inv k, map_inv₀]
        exact Subfield.inv_mem _ (Subfield.subset_closure (hφA _ hk))
  have w762077 : ∀ x : K', ∃ a ∈ A, ∃ b ∈ A, a / b = x := by
    intro x
    have hx : x ∈ Subfield.closure (A : Set K') := by rw [w005232]; exact Subfield.mem_top x
    rw [Subfield.mem_closure_iff] at hx
    obtain ⟨a, ha, b, hb, rfl⟩ := hx
    have w890153 : Subring.closure (A : Set K') = A.toSubring := Subring.closure_eq A.toSubring
    rw [w890153] at ha hb
    exact ⟨a, ha, b, hb, rfl⟩
  have w824173 : ∀ x : K', x ∈ ι.range ∨ x⁻¹ ∈ ι.range := by
    intro x
    obtain ⟨a, ha, b, hb, rfl⟩ := w762077 x
    obtain ⟨c, hc' | hc'⟩ :=
      ValuationRing.cond (algebraMap A (Localization.AtPrime P) ⟨a, ha⟩) (algebraMap A _ ⟨b, hb⟩)
    · right
      by_cases ha0 : a = 0
      · simp [ha0]
      · have h := congrArg ι hc'
        simp only [map_mul, hι] at h
        exact (AlgHom.mem_range ι).mpr ⟨c, by rw [inv_div, ← h, mul_div_cancel_left₀ _ ha0]⟩
    · left
      by_cases w055743 : b = 0
      · simp [w055743]
      · have h := congrArg ι hc'
        simp only [map_mul, hι] at h
        exact (AlgHom.mem_range ι).mpr ⟨c, by rw [← h, mul_div_cancel_left₀ _ w055743]⟩
  let w467740 : K' → Prop := fun f => ∃ c : Fin g → K', (∀ i, c i ∈ ι.range) ∧
    KaehlerDifferential.D L' K' f = ∑ i, c i • KaehlerDifferential.D L' K' (algebraMap K K' (T i))
  have w995637 : ∀ f h, w467740 f → w467740 h → w467740 (f + h) := by
    rintro f h ⟨c, hc1, w009678⟩ ⟨d, w110546, w469865⟩
    refine ⟨c + d, fun i => add_mem (hc1 i) (w110546 i), ?_⟩
    simp only [map_add, w009678, w469865, Pi.add_apply, add_smul, Finset.sum_add_distrib]
  have w946861 : ∀ f h, f ∈ ι.range → h ∈ ι.range → w467740 f → w467740 h → w467740 (f * h) := by
    rintro f h hf hh ⟨c, hc1, w009678⟩ ⟨d, w110546, w469865⟩
    refine ⟨fun i => f * d i + h * c i,
      fun i => add_mem (mul_mem hf (w110546 i)) (mul_mem hh (hc1 i)), ?_⟩
    rw [Derivation.leibniz, w009678, w469865, Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [add_smul, mul_smul]
  have w729437 : ∀ s, s⁻¹ ∈ ι.range → w467740 s → w467740 s⁻¹ := by
    rintro s hs ⟨c, hc1, w009678⟩
    refine ⟨fun i => -s⁻¹ ^ 2 * c i, fun i => mul_mem (neg_mem (pow_mem hs 2)) (hc1 i), ?_⟩
    rw [Derivation.leibniz_inv, w009678, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [mul_smul]
  have w708935 : ∀ r : 𝓞 L', w467740 (algebraMap (𝓞 L') K' r) := by
    intro r
    refine ⟨0, fun i => zero_mem _, ?_⟩
    rw [IsScalarTower.algebraMap_apply (𝓞 L') L' K', Derivation.map_algebraMap]
    simp
  have w799368 : ∀ o ∈ O, w467740 (algebraMap K K' o) := by
    intro o ho
    obtain ⟨a, w350689, w158765⟩ := w477261 o ho
    letI : Algebra L K' := ((algebraMap K K').comp (algebraMap L K)).toAlgebra
    haveI : IsScalarTower L K K' := IsScalarTower.of_algebraMap_eq fun x => rfl
    haveI : IsScalarTower L L' K' := IsScalarTower.of_algebraMap_eq fun x => RingHom.congr_fun hc.1 x
    haveI : SMulCommClass L' K K' := ⟨fun a b c => by simp only [Algebra.smul_def]; ring⟩
    refine ⟨fun i => algebraMap K K' (a i), fun i => w309377 _ (hφA _ (w350689 i)), ?_⟩
    have h := congrArg (KaehlerDifferential.map L L' K K') w158765
    rw [KaehlerDifferential.map_D, map_sum] at h
    rw [h]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, KaehlerDifferential.map_D, algebraMap_smul]
  have hSA : ∀ x ∈ A, w467740 x := by
    intro x hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨o, ho, rfl⟩ := hx
      exact w799368 o ho
    | algebraMap r => exact w708935 r
    | add x y _ _ hx hy => exact w995637 x y hx hy
    | mul x y hx' hy' hx hy => exact w946861 x y (w309377 x hx') (w309377 y hy') hx hy
  refine ⟨ι.range, ⟨⟨w824173, ?_, ?_⟩, ?_, fun i => w309377 _ (hφA _ (hmem i)), hI L K L' K' T hc hindep, ?_⟩,
    fun x hx => w309377 _ (hφA x hx)⟩
  · haveI : Algebra.EssFiniteType A (Localization.AtPrime P) :=
      Algebra.EssFiniteType.of_isLocalization _ P.primeCompl
    haveI : Algebra.EssFiniteType (𝓞 L') (Localization.AtPrime P) :=
      Algebra.EssFiniteType.comp (𝓞 L') A _
    exact (Algebra.EssFiniteType.iff_of_algEquiv (AlgEquiv.ofInjective ι w337739)).mp inferInstance
  · haveI : Algebra.FormallySmooth A (Localization.AtPrime P) :=
      Algebra.FormallySmooth.of_isLocalization P.primeCompl
    haveI : Algebra.FormallySmooth (𝓞 L') (Localization.AtPrime P) :=
      Algebra.FormallySmooth.comp (𝓞 L') A _
    exact Algebra.FormallySmooth.of_equiv (AlgEquiv.ofInjective ι w337739)
  · intro c
    let V : ValuationSubring L' :=
      { (ι.range.toSubring).comap (algebraMap L' K') with
        mem_or_inv_mem' := fun x => by
          rcases w824173 (algebraMap L' K' x) with h | h
          · exact Or.inl h
          · exact Or.inr (show algebraMap L' K' x⁻¹ ∈ ι.range by rw [map_inv₀]; exact h) }
    refine hW L' w' V (fun r => ?_) (fun r hr x hx h1 => ?_) c
    · have h := ι.range.algebraMap_mem r
      rw [IsScalarTower.algebraMap_apply (𝓞 L') L' K'] at h
      exact h
    · have hx' : algebraMap L' K' x ∈ ι.range := hx
      obtain ⟨y, hy⟩ := (AlgHom.mem_range ι).mp hx'
      have w518737 : algebraMap (𝓞 L') A r ∈ P := by
        rw [← Ideal.mem_comap, hPQ]
        exact hr
      have h2 : algebraMap (𝓞 L') K' r * algebraMap L' K' x = 1 := by
        rw [IsScalarTower.algebraMap_apply (𝓞 L') L' K', ← map_mul]
        exact (congrArg (algebraMap L' K') h1).trans (map_one _)
      have w603954 : IsUnit (algebraMap (𝓞 L') (Localization.AtPrime P) r) := by
        refine isUnit_iff_exists_inv.mpr ⟨y, w337739 ?_⟩
        rw [map_mul, map_one, hy, AlgHom.commutes, h2]
      rw [IsScalarTower.algebraMap_apply (𝓞 L') A (Localization.AtPrime P)] at w603954
      exact (IsLocalization.AtPrime.isUnit_to_map_iff _ P _).mp w603954 w518737
  · intro f hf
    obtain ⟨z, rfl⟩ := (AlgHom.mem_range ι).mp hf
    obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective P.primeCompl z
    dsimp only
    have w585401 : ((s : A) : K')⁻¹ ∈ ι.range :=
      (AlgHom.mem_range ι).mpr ⟨IsLocalization.mk' _ (1 : A) s, by rw [w160328]; simp⟩
    rw [w160328, div_eq_mul_inv]
    exact w946861 _ _ (w309377 _ a.2) w585401 (hSA _ a.2) (w729437 _ w585401 (hSA _ s.1.2))

end w439130.w611278.w681870.w398652
