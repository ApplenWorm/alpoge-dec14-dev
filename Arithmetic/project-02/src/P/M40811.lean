import P.M58392

noncomputable section

namespace w439130.w285463

open w705092

namespace w837418

open IsLocalRing
open scoped TensorProduct

attribute [local instance] Ideal.Quotient.field

theorem w621416 (O F E : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [Field F] [Algebra O F] [IsFractionRing O F] [PerfectField F] [CommRing E] [IsReduced E]
    [Algebra F E] [Algebra O E] [IsScalarTower O F E] [FiniteDimensional F E] :
    Module.Finite O (integralClosure O E) := by
  have : IsArtinianRing E := IsArtinianRing.of_finite F E
  have hfin (m : MaximalSpectrum E) : Module.Finite O (integralClosure O (E ⧸ m.asIdeal)) := by
    have : FiniteDimensional F (E ⧸ m.asIdeal) :=
      Module.Finite.of_surjective (Ideal.Quotient.mkₐ F m.asIdeal).toLinearMap
        (Ideal.Quotient.mkₐ_surjective F _)
    have : Algebra.IsAlgebraic F (E ⧸ m.asIdeal) := Algebra.IsAlgebraic.of_finite _ _
    have : Algebra.IsSeparable F (E ⧸ m.asIdeal) :=
      Algebra.IsAlgebraic.isSeparable_of_perfectField
    exact IsIntegralClosure.finite O F (E ⧸ m.asIdeal) (integralClosure O (E ⧸ m.asIdeal))
  let φ : integralClosure O E →ₐ[O]
      ∀ m : MaximalSpectrum E, integralClosure O (E ⧸ m.asIdeal) :=
    AlgHom.pi fun m => ((Ideal.Quotient.mkₐ O m.asIdeal).comp
      (integralClosure O E).val).codRestrict _ fun x => x.2.map (Ideal.Quotient.mkₐ O m.asIdeal)
  refine Module.Finite.of_injective φ.toLinearMap fun x y hxy => ?_
  apply Subtype.ext
  apply (IsArtinianRing.equivPi E).injective
  funext m
  rw [IsArtinianRing.equivPi_apply, IsArtinianRing.equivPi_apply]
  exact congrArg Subtype.val (congrFun hxy m)

theorem w659492 (O S : Type) [CommRing O] [IsLocalRing O]
    [PerfectField (O ⧸ maximalIdeal O)] [CommRing S] [Algebra O S] [Module.Finite O S]
    (w062432 : ((maximalIdeal O).map (algebraMap O S)).IsRadical) :
    Algebra.FormallyUnramified O S := by
  have : IsReduced (S ⧸ (maximalIdeal O).map (algebraMap O S)) :=
    (Ideal.isRadical_iff_quotient_reduced _).mp w062432
  have : Module.Finite O (S ⧸ (maximalIdeal O).map (algebraMap O S)) :=
    Module.Finite.of_surjective (Ideal.Quotient.mkₐ O _).toLinearMap
      (Ideal.Quotient.mkₐ_surjective O _)
  have : Module.Finite (O ⧸ maximalIdeal O) (S ⧸ (maximalIdeal O).map (algebraMap O S)) :=
    Module.Finite.of_restrictScalars_finite O _ _
  have : IsArtinianRing (S ⧸ (maximalIdeal O).map (algebraMap O S)) :=
    IsArtinianRing.of_finite (O ⧸ maximalIdeal O) _
  have hB : Algebra.FormallyUnramified (O ⧸ maximalIdeal O)
      (S ⧸ (maximalIdeal O).map (algebraMap O S)) := by
    have (m : MaximalSpectrum (S ⧸ (maximalIdeal O).map (algebraMap O S))) :
        Algebra.FormallyUnramified (O ⧸ maximalIdeal O) (_ ⧸ m.asIdeal) := by
      have : Module.Finite (O ⧸ maximalIdeal O) (_ ⧸ m.asIdeal) :=
        Module.Finite.of_surjective
          (Ideal.Quotient.mkₐ (O ⧸ maximalIdeal O) m.asIdeal).toLinearMap
          (Ideal.Quotient.mkₐ_surjective (O ⧸ maximalIdeal O) m.asIdeal)
      have : Algebra.IsAlgebraic (O ⧸ maximalIdeal O) (_ ⧸ m.asIdeal) :=
        Algebra.IsAlgebraic.of_finite _ _
      have : Algebra.IsSeparable (O ⧸ maximalIdeal O) (_ ⧸ m.asIdeal) :=
        Algebra.IsAlgebraic.isSeparable_of_perfectField
      exact Algebra.FormallyUnramified.of_isSeparable _ _
    exact .of_equiv ((IsArtinianRing.equivPi _).restrictScalars (O ⧸ maximalIdeal O)).symm
  have : Algebra.FormallyUnramified O (S ⧸ (maximalIdeal O).map (algebraMap O S)) :=
    .comp O (O ⧸ maximalIdeal O) _
  have hsub : Subsingleton ((S ⧸ (maximalIdeal O).map (algebraMap O S)) ⊗[S] Ω[S⁄O]) := by
    refine subsingleton_of_forall_eq 0 fun x => ?_
    obtain ⟨x, rfl⟩ := (KaehlerDifferential.exact_kerCotangentToTensor_mapBaseChange O S
      (S ⧸ (maximalIdeal O).map (algebraMap O S)) Ideal.Quotient.mk_surjective x).mp
      (Subsingleton.elim _ _)
    obtain ⟨⟨x, hx⟩, rfl⟩ := Ideal.toCotangent_surjective _ x
    simp only [KaehlerDifferential.kerCotangentToTensor_toCotangent]
    replace hx : x ∈ (maximalIdeal O).map (algebraMap O S) := by
      rw [RingHom.mem_ker, Ideal.Quotient.algebraMap_eq, Ideal.Quotient.eq_zero_iff_mem] at hx
      exact hx
    induction hx using Submodule.span_induction with
    | zero => simp
    | mem x h => obtain ⟨x, hx, rfl⟩ := h; simp
    | add x y hx hy _ _ => simp [*, TensorProduct.tmul_add]
    | smul a x hx _ =>
      have : Ideal.Quotient.mk ((maximalIdeal O).map (algebraMap O S)) x = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr hx
      simp [*, TensorProduct.tmul_add, TensorProduct.smul_tmul', ← Algebra.algebraMap_eq_smul_one]
  have hq : Subsingleton
      (Ω[S⁄O] ⧸ (maximalIdeal O).map (algebraMap O S) • (⊤ : Submodule S Ω[S⁄O])) :=
    (TensorProduct.quotTensorEquivQuotSMul Ω[S⁄O] _).symm.injective.subsingleton
  have htop := Submodule.Quotient.subsingleton_iff.mp hq
  have : Algebra.IsIntegral O S := inferInstance
  have w083319 : (maximalIdeal O).map (algebraMap O S) ≤ (⊥ : Ideal S).jacobson := by
    rw [Ideal.map_le_iff_le_comap]
    intro a ha
    rw [Ideal.mem_comap, Ideal.jacobson, Ideal.mem_sInf]
    rintro M ⟨-, hM⟩
    have hc := Ideal.isMaximal_comap_of_isIntegral_of_isMaximal (algebraMap O S)
      (fun x => Algebra.IsIntegral.isIntegral x) M
    rw [← Ideal.mem_comap, IsLocalRing.eq_maximalIdeal hc]
    exact ha
  have : Algebra.FiniteType O S := Module.Finite.finiteType S
  have w976298 : (⊤ : Submodule S Ω[S⁄O]) = ⊥ :=
    Submodule.eq_bot_of_le_smul_of_le_jacobson_bot _ ⊤ (Module.finite_def.mp inferInstance)
      htop.ge w083319
  rw [Algebra.formallyUnramified_iff]
  exact subsingleton_of_forall_eq 0 fun ω => (Submodule.mem_bot S).mp (w976298 ▸ Submodule.mem_top)

end w837418

theorem w837418 : w712190 := by
  intro _ O F _ _ _ _ _ _ hF hk E _ _ _ _ _ _ C π hπ w579527 hsurj w062432
  have hfin := w837418.w621416 O F E
  have hm : IsLocalRing.maximalIdeal O = Ideal.span {π} :=
    (IsDiscreteValuationRing.irreducible_iff_uniformizer π).mp hπ
  have w422071 : π ∈ IsLocalRing.maximalIdeal O := hm ▸ Ideal.mem_span_singleton_self π
  have hle : Subalgebra.toSubmodule (integralClosure O E) ≤ Subalgebra.toSubmodule C := by
    refine Submodule.le_of_le_smul_of_le_jacobson_bot (I := IsLocalRing.maximalIdeal O)
      (Module.Finite.iff_fg.mp hfin) ?_ ?_
    · rw [IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top]
    · intro e he
      obtain ⟨c, hc, e', w681963, rfl⟩ := hsurj e he
      exact Submodule.add_mem_sup hc (Submodule.smul_mem_smul w422071 w681963)
  have w794002 : C = integralClosure O E := le_antisymm w579527 fun x hx => hle hx
  subst w794002
  refine ⟨hfin, ?_⟩
  let _ : Field (O ⧸ IsLocalRing.maximalIdeal O) := Ideal.Quotient.field _
  have : PerfectField (O ⧸ IsLocalRing.maximalIdeal O) := hk
  refine w837418.w659492 O _ ?_
  rw [Ideal.isRadical_iff_pow_one_lt 2 one_lt_two]
  intro x hx
  rw [hm, Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton'] at hx ⊢
  obtain ⟨y, hy⟩ := hx
  have hy' : (x : E) ^ 2 = π • (y : E) := by
    have := congrArg Subtype.val hy
    simp only [Subalgebra.coe_mul, Subalgebra.coe_pow, Subalgebra.coe_algebraMap] at this
    rw [← this, Algebra.smul_def, mul_comm]
  obtain ⟨e'', he'', hxe⟩ := w062432 x x.2 y y.2 hy'
  refine ⟨⟨e'', he''⟩, Subtype.ext ?_⟩
  simp only [Subalgebra.coe_mul, Subalgebra.coe_algebraMap]
  rw [hxe, Algebra.smul_def, mul_comm]

end w439130.w285463
