import P.M82316

noncomputable section

namespace w439130.w902588.w984841

open Module Polynomial IntermediateField
open scoped NNReal Classical IntermediateField.algebraAdjoinAdjoin

private lemma w206284 {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] (f a : F)
    [FiniteDimensional Ω⟮f⟯ F] (ha : IsIntegral (Algebra.adjoin Ω {f}) a)
    (x : AlgebraicClosure Ω⟮f⟯)
    (hx : ((LinearMap.mulLeft Ω⟮f⟯ a).charpoly.map (algebraMap Ω⟮f⟯ (AlgebraicClosure Ω⟮f⟯))).IsRoot x) :
    IsIntegral (Algebra.adjoin Ω {f}) x := by
  set R := Algebra.adjoin Ω {f}
  set K := Ω⟮f⟯
  set T := AlgebraicClosure K
  let bs := Module.finBasis K F
  have hn : 0 < Module.finrank K F := Module.finrank_pos
  have : Nonempty (Fin (Module.finrank K F)) := ⟨⟨0, hn⟩⟩
  set M := LinearMap.toMatrix bs bs (LinearMap.mulLeft K a)
  rw [← LinearMap.charpoly_toMatrix _ bs, ← Matrix.charpoly_map] at hx
  have w217862 := Matrix.mem_spectrum_of_isRoot_charpoly hx
  set g := minpoly R a
  have hK : aeval M (g.map (algebraMap R K)) = 0 := by
    have h1 : aeval (LinearMap.mulLeft K a) (g.map (algebraMap R K)) = 0 := by
      have h2 : LinearMap.mulLeft K a = Algebra.lmul K F a := rfl
      rw [h2, Polynomial.aeval_algHom_apply, Polynomial.aeval_map_algebraMap, minpoly.aeval, map_zero]
    have h3 := Polynomial.aeval_algHom_apply (LinearMap.toMatrixAlgEquiv bs).toAlgHom
      (LinearMap.mulLeft K a) (g.map (algebraMap R K))
    rw [h1, map_zero] at h3
    exact h3
  have hT : aeval (M.map (algebraMap K T)) (g.map (algebraMap R T)) = 0 := by
    have h4 : M.map (algebraMap K T) = (Algebra.ofId K T).mapMatrix M := rfl
    rw [IsScalarTower.algebraMap_eq R K T, ← Polynomial.map_map, Polynomial.aeval_map_algebraMap, h4,
      Polynomial.aeval_algHom_apply, hK, map_zero]
  have h5 := spectrum.subset_polynomial_aeval (M.map (algebraMap K T)) (g.map (algebraMap R T))
    (Set.mem_image_of_mem _ w217862)
  rw [hT, spectrum.zero_eq, Set.mem_singleton_iff] at h5
  exact ⟨g, minpoly.monic ha, by rw [← Polynomial.eval_map]; exact h5⟩

private lemma w971671 {Ω F : Type} [Field Ω] [Field F] [Algebra Ω F] (f a : F)
    (hf : Transcendental Ω f) [FiniteDimensional Ω⟮f⟯ F] (ha : IsIntegral (Algebra.adjoin Ω {f}) a)
    (k : ℕ) : ∃ q : Polynomial Ω, (((LinearMap.mulLeft Ω⟮f⟯ a).charpoly.coeff k : Ω⟮f⟯) : F) = aeval f q := by
  set R := Algebra.adjoin Ω {f}
  set K := Ω⟮f⟯
  set T := AlgebraicClosure K
  have : IsIntegrallyClosed R :=
    IsIntegrallyClosed.of_equiv (Polynomial.algEquivOfTranscendental Ω f hf).toRingEquiv
  have w295639 := (LinearMap.charpoly_monic (LinearMap.mulLeft K a)).map (algebraMap K T)
  have w251034 := Polynomial.isIntegral_coeff_of_factors (R := R)
    ((LinearMap.mulLeft K a).charpoly.map (algebraMap K T))
    (by rw [w295639.leadingCoeff]; exact isIntegral_one) (IsAlgClosed.splits _)
    (w206284 f a ha) k
  rw [Polynomial.coeff_map] at w251034
  have hc : IsIntegral R ((LinearMap.mulLeft K a).charpoly.coeff k) :=
    (isIntegral_algHom_iff (IsScalarTower.toAlgHom R K T) (algebraMap K T).injective).mp w251034
  obtain ⟨r, hr⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral hc
  obtain ⟨q, hq⟩ := Algebra.adjoin_mem_exists_aeval Ω f r.2
  refine ⟨q, ?_⟩
  rw [← hr, hq]
  rfl

theorem w501042 : w554834 := by
  intro hC hPL w669937 w282145 w353937 L Ω F _ _ _ _ _ _ b S V hb hV f hf a ha
  obtain ⟨i0⟩ := S.pos
  have hg0 : w549286 b (V.v i0) f := (hf _).2 ⟨i0, rfl⟩
  have hnc : ∀ c : Ω, f ≠ algebraMap Ω F c := ((w669937 L Ω F b hb (V.v i0) f).2 hg0).2.2.1
  have hT : Transcendental Ω f := (w282145 L Ω F b hb (V.v i0) f hg0).2.1
  have : FiniteDimensional Ω⟮f⟯ F := (hC.w438562 Ω F f hnc).1
  have hint : a ∈ integralClosure (Algebra.adjoin Ω {f}) F := (hC.w409667 Ω F f a hnc).2 ha.1
  set χ := (LinearMap.mulLeft Ω⟮f⟯ a).charpoly with hχ
  have w295639 : χ.Monic := LinearMap.charpoly_monic _
  choose q hq using w971671 f a hT hint
  refine ⟨χ.natDegree, fun j => q j, fun j => ?_, ?_⟩
  · rw [← (w282145 L Ω F b hb (V.v i0) f hg0).1 (q j), ← hq j]
    exact (w353937 L Ω F b hb f S.ι V.v hf a ha.2 i0).2 j
  · have h0 : aeval a χ = 0 := Algebra.aeval_self_charpoly_lmul (R := Ω⟮f⟯) a
    rw [w295639.as_sum] at h0
    simp only [map_add, map_pow, aeval_X, map_sum, map_mul, aeval_C] at h0
    rw [← h0, Finset.sum_range (fun i => algebraMap Ω⟮f⟯ F (χ.coeff i) * a ^ i)]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← hq j]
    rfl

end w439130.w902588.w984841
