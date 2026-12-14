import P.M36082

open MvPolynomial

namespace w439130.w733592.w973880

theorem w212412 {F : Type} [Field F] [CharZero F] {r : ℕ} {t : Fin r → F}
    (hFG : (⊤ : IntermediateField ℚ F).FG) (hT : IsTranscendenceBasis ℚ t) :
    ∃ (θ : F) (P u v : Polynomial (MvPolynomial (Fin r) ℚ)) (ρ : MvPolynomial (Fin r) ℚ),
      P.Monic ∧ Irreducible P ∧ 0 < P.natDegree ∧
      P.eval₂ (MvPolynomial.aeval t : MvPolynomial (Fin r) ℚ →ₐ[ℚ] F).toRingHom θ = 0 ∧
      IntermediateField.adjoin ℚ (insert θ (Set.range t)) = ⊤ ∧
      ρ ≠ 0 ∧ u * P + v * Polynomial.derivative P = Polynomial.C ρ ∧
      ∀ x : F, ∃ (a : Fin P.natDegree → MvPolynomial (Fin r) ℚ) (b : MvPolynomial (Fin r) ℚ),
        b ≠ 0 ∧
        x = ∑ j, MvPolynomial.aeval t (a j) / MvPolynomial.aeval t b * θ ^ (j : ℕ) := by
  classical
  have hinj : Function.Injective (MvPolynomial.aeval t : MvPolynomial (Fin r) ℚ →ₐ[ℚ] F) := hT.1
  let _ : Algebra (MvPolynomial (Fin r) ℚ) F :=
    (MvPolynomial.aeval t : MvPolynomial (Fin r) ℚ →ₐ[ℚ] F).toRingHom.toAlgebra
  have w845738 : ∀ p, algebraMap (MvPolynomial (Fin r) ℚ) F p = MvPolynomial.aeval t p := fun _ => rfl
  have _ : FaithfulSMul (MvPolynomial (Fin r) ℚ) F :=
    (faithfulSMul_iff_algebraMap_injective _ F).2 hinj
  let _ : Algebra (FractionRing (MvPolynomial (Fin r) ℚ)) F := FractionRing.liftAlgebra _ F
  have w251451 : Function.Injective
      (algebraMap (MvPolynomial (Fin r) ℚ) (FractionRing (MvPolynomial (Fin r) ℚ))) :=
    IsFractionRing.injective _ _
  have _ : Algebra.IsAlgebraic (MvPolynomial (Fin r) ℚ) F := by
    have := hT.isAlgebraic
    exact Algebra.IsAlgebraic.of_ringHom_of_comp_eq (S := Algebra.adjoin ℚ (Set.range t)) (B := F)
      hT.1.aevalEquiv.toRingHom (RingHom.id F) hT.1.aevalEquiv.surjective Function.injective_id
      (RingHom.ext fun p => hT.1.algebraMap_aevalEquiv p)
  have _ : Algebra.IsAlgebraic (FractionRing (MvPolynomial (Fin r) ℚ)) F :=
    Algebra.IsAlgebraic.extendScalars w251451
  have _ : CharZero (FractionRing (MvPolynomial (Fin r) ℚ)) :=
    ⟨fun a b h => Nat.cast_injective (R := F) (by simpa using congrArg (algebraMap _ F) h)⟩
  have _ : FiniteDimensional (FractionRing (MvPolynomial (Fin r) ℚ)) F := by
    obtain ⟨S, hS⟩ := hFG
    have w387574 :
        IntermediateField.adjoin (FractionRing (MvPolynomial (Fin r) ℚ)) (S : Set F) = ⊤ := by
      rw [eq_top_iff]
      intro x _
      have hx : x ∈ (IntermediateField.adjoin ℚ (S : Set F)).toSubfield := by rw [hS]; trivial
      rw [IntermediateField.adjoin_toSubfield] at hx
      refine (Subfield.closure_le (t := (IntermediateField.adjoin
        (FractionRing (MvPolynomial (Fin r) ℚ)) (S : Set F)).toSubfield)).2 ?_ hx
      rintro _ (⟨q, rfl⟩ | hy)
      · rw [eq_ratCast]; exact SubfieldClass.ratCast_mem _ q
      · exact IntermediateField.subset_adjoin _ _ hy
    have hfd : FiniteDimensional (FractionRing (MvPolynomial (Fin r) ℚ))
        (IntermediateField.adjoin (FractionRing (MvPolynomial (Fin r) ℚ)) (S : Set F)) :=
      IntermediateField.finiteDimensional_adjoin fun x _ => Algebra.IsIntegral.isIntegral x
    rw [w387574] at hfd
    exact IntermediateField.topEquiv.toLinearEquiv.finiteDimensional
  obtain ⟨α, hα⟩ := Field.exists_primitive_element (FractionRing (MvPolynomial (Fin r) ℚ)) F
  obtain ⟨y, hy0, w188311⟩ :=
    (Algebra.IsAlgebraic.isAlgebraic (R := MvPolynomial (Fin r) ℚ) α).exists_integral_multiple
  set θ := y • α with hθ
  have hy : algebraMap (MvPolynomial (Fin r) ℚ) F y ≠ 0 := (map_ne_zero_iff _ hinj).2 hy0
  have w606699 : IntermediateField.adjoin (FractionRing (MvPolynomial (Fin r) ℚ)) {θ} = ⊤ := by
    refine top_le_iff.1 (hα ▸ IntermediateField.adjoin_simple_le_iff.2 ?_)
    have w852969 : α = (algebraMap (FractionRing (MvPolynomial (Fin r) ℚ)) F
        (algebraMap (MvPolynomial (Fin r) ℚ) _ y))⁻¹ * θ := by
      rw [← IsScalarTower.algebraMap_apply, hθ, Algebra.smul_def, inv_mul_cancel_left₀ hy]
    rw [w852969]
    exact mul_mem (inv_mem (IntermediateField.algebraMap_mem _ _))
      (IntermediateField.mem_adjoin_simple_self _ θ)
  set P := minpoly (MvPolynomial (Fin r) ℚ) θ with w799076
  have w022361 : P.Monic := minpoly.monic w188311
  have w513159 : 0 < P.natDegree := minpoly.natDegree_pos w188311
  have hPK : minpoly (FractionRing (MvPolynomial (Fin r) ℚ)) θ =
      P.map (algebraMap (MvPolynomial (Fin r) ℚ) (FractionRing (MvPolynomial (Fin r) ℚ))) :=
    minpoly.isIntegrallyClosed_eq_field_fractions' _ w188311
  have w400595 : (P.map (algebraMap (MvPolynomial (Fin r) ℚ)
      (FractionRing (MvPolynomial (Fin r) ℚ)))).Monic := w022361.map _
  have w759186 : (P.map (algebraMap (MvPolynomial (Fin r) ℚ)
      (FractionRing (MvPolynomial (Fin r) ℚ)))).natDegree = P.natDegree := w022361.natDegree_map _
  have w570931 : Polynomial.aeval θ (P.map (algebraMap (MvPolynomial (Fin r) ℚ)
      (FractionRing (MvPolynomial (Fin r) ℚ)))) = 0 := by
    rw [← hPK]; exact minpoly.aeval _ θ
  have hrep : ∀ x : F, ∃ (a : Fin P.natDegree → MvPolynomial (Fin r) ℚ)
      (b : MvPolynomial (Fin r) ℚ),
      b ≠ 0 ∧ x = ∑ j, MvPolynomial.aeval t (a j) / MvPolynomial.aeval t b * θ ^ (j : ℕ) := by
    intro x
    have hx : x ∈
        (IntermediateField.adjoin (FractionRing (MvPolynomial (Fin r) ℚ)) {θ}).toSubalgebra := by
      rw [w606699]; trivial
    rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
      (Algebra.IsAlgebraic.isAlgebraic θ),
      Algebra.adjoin_singleton_eq_range_aeval] at hx
    obtain ⟨q, rfl⟩ := hx
    set q' := q %ₘ
      P.map (algebraMap (MvPolynomial (Fin r) ℚ) (FractionRing (MvPolynomial (Fin r) ℚ)))
    have hq' : Polynomial.aeval θ q' = Polynomial.aeval θ q :=
      Polynomial.aeval_modByMonic_eq_self_of_root w570931
    have hlt : q'.natDegree < P.natDegree := by
      rw [← w759186]
      refine Polynomial.natDegree_modByMonic_lt _ w400595 fun h => ?_
      have := congrArg Polynomial.natDegree h
      rw [w759186, Polynomial.natDegree_one] at this
      omega
    obtain ⟨d, hd, w190203⟩ := IsLocalization.integerNormalization_spec
      (nonZeroDivisors (MvPolynomial (Fin r) ℚ)) q'
    refine ⟨fun j => (IsLocalization.integerNormalization
      (nonZeroDivisors (MvPolynomial (Fin r) ℚ)) q').coeff j, d, nonZeroDivisors.ne_zero hd, ?_⟩
    have hd' : MvPolynomial.aeval t d ≠ 0 := (map_ne_zero_iff _ hinj).2 (nonZeroDivisors.ne_zero hd)
    change (Polynomial.aeval θ q : F) = _
    rw [← hq', Polynomial.aeval_eq_sum_range' hlt, Finset.sum_range]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Algebra.smul_def]
    congr 1
    rw [eq_div_iff hd']
    have hc := congrArg (fun p => Polynomial.coeff p j) w190203
    rw [Polynomial.coeff_map, Polynomial.coeff_smul, Algebra.smul_def] at hc
    beta_reduce
    rw [← w845738, ← w845738]
    conv_rhs => rw [IsScalarTower.algebraMap_apply (MvPolynomial (Fin r) ℚ)
      (FractionRing (MvPolynomial (Fin r) ℚ)) F, hc]
    rw [map_mul, ← IsScalarTower.algebraMap_apply, mul_comm]
  have hsep : (P.map (algebraMap (MvPolynomial (Fin r) ℚ)
      (FractionRing (MvPolynomial (Fin r) ℚ)))).Separable := by
    rw [← hPK]; exact (minpoly.irreducible (Algebra.IsIntegral.isIntegral θ)).separable
  obtain ⟨a, b, hab⟩ := hsep
  obtain ⟨c₁, hc₁, ha⟩ := IsLocalization.integerNormalization_spec
    (nonZeroDivisors (MvPolynomial (Fin r) ℚ)) a
  obtain ⟨c₂, hc₂, hb⟩ := IsLocalization.integerNormalization_spec
    (nonZeroDivisors (MvPolynomial (Fin r) ℚ)) b
  refine ⟨θ, P, Polynomial.C c₂ * IsLocalization.integerNormalization
      (nonZeroDivisors (MvPolynomial (Fin r) ℚ)) a,
    Polynomial.C c₁ * IsLocalization.integerNormalization
      (nonZeroDivisors (MvPolynomial (Fin r) ℚ)) b, c₁ * c₂, w022361,
    (minpoly.prime_of_isIntegrallyClosed w188311).irreducible, w513159,
    (Polynomial.aeval_def θ P).symm.trans (minpoly.aeval _ θ), ?_,
    mul_ne_zero (nonZeroDivisors.ne_zero hc₁) (nonZeroDivisors.ne_zero hc₂), ?_, hrep⟩
  ·
    rw [eq_top_iff]
    intro x _
    obtain ⟨a, b, -, rfl⟩ := hrep x
    have hmem : ∀ p : MvPolynomial (Fin r) ℚ,
        MvPolynomial.aeval t p ∈ IntermediateField.adjoin ℚ (insert θ (Set.range t)) := by
      intro p
      have h1 : MvPolynomial.aeval t p ∈ Algebra.adjoin ℚ (Set.range t) := by
        rw [Algebra.adjoin_range_eq_range_aeval]; exact ⟨p, rfl⟩
      exact (Algebra.adjoin_le fun z hz => IntermediateField.subset_adjoin ℚ _
        (Set.mem_insert_of_mem _ hz) : Algebra.adjoin ℚ (Set.range t) ≤
          (IntermediateField.adjoin ℚ (insert θ (Set.range t))).toSubalgebra) h1
    exact sum_mem fun j _ => mul_mem (div_mem (hmem _) (hmem _))
      (pow_mem (IntermediateField.subset_adjoin ℚ _ (Set.mem_insert _ _)) _)
  ·
    apply Polynomial.map_injective _ w251451
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, ha, hb,
      ← Polynomial.derivative_map, Algebra.smul_def, Polynomial.algebraMap_apply, map_mul]
    linear_combination (Polynomial.C (algebraMap (MvPolynomial (Fin r) ℚ)
      (FractionRing (MvPolynomial (Fin r) ℚ)) c₁) * Polynomial.C (algebraMap
        (MvPolynomial (Fin r) ℚ) (FractionRing (MvPolynomial (Fin r) ℚ)) c₂)) * hab

end w439130.w733592.w973880
