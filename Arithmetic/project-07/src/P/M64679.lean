module
public import P.M43139

@[expose] public section

namespace w387988

open IsDedekindDomain NumberField WeierstrassCurve Module

variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]

theorem w188845 (P : HeightOneSpectrum (𝓞 L))
    (H : Subgroup (L ≃ₐ[F] L)) (hH : H ≤ w591027 F P) {y : L} (hy : ∀ σ ∈ H, σ y = y) :
    (Nat.card H : ℤ) ∣ w698702 P y := by
  set K : IntermediateField F L := IntermediateField.fixedField H
  have w275887 : y ∈ K := (IntermediateField.mem_fixedField_iff H y).mpr hy
  let v : HeightOneSpectrum (𝓞 K) :=
    ⟨P.asIdeal.comap (algebraMap (𝓞 K) (𝓞 L)), Ideal.comap_isPrime _ _,
      Ideal.IsIntegral.under_ne_bot (𝓞 K) P.ne_bot⟩
  have w953168 : P.asIdeal.LiesOver v.asIdeal := ⟨rfl⟩
  have w107972 := HeightOneSpectrum.valuation_liesOver L v P (⟨y, w275887⟩ : K)
  have w472461 : w698702 P y =
      (v.asIdeal.ramificationIdx' P.asIdeal : ℤ) * w698702 v (⟨y, w275887⟩ : K) := by
    change -WithZero.log (P.valuation L (algebraMap K L ⟨y, w275887⟩)) = _
    rw [← w107972, WithZero.log_pow, w698702, nsmul_eq_mul, mul_neg]
  have hcard : Nat.card (L ≃ₐ[K] L) = Nat.card H :=
    (Nat.card_congr (IntermediateField.subgroupEquivAlgEquiv H).toEquiv).symm
  have : IsGalois K L := IsGalois.of_card_aut_eq_finrank K L
    (hcard.trans (IntermediateField.finrank_fixedField_eq_card H).symm)
  have he : v.asIdeal.ramificationIdx' P.asIdeal = Nat.card H := by
    have := IsGaloisGroup.of_isFractionRing (L ≃ₐ[K] L) (𝓞 K) (𝓞 L) K L
    rw [Ideal.ramificationIdx'_eq_ramificationIdx v.asIdeal P.asIdeal v.ne_bot,
      ← Ideal.ramificationIdxIn_eq_ramificationIdx v.asIdeal P.asIdeal (L ≃ₐ[K] L),
      ← Ideal.card_inertia_eq_ramificationIdxIn (G := L ≃ₐ[K] L) v.asIdeal P.asIdeal]
    have htop : P.asIdeal.inertia (L ≃ₐ[K] L) = ⊤ := by
      refine eq_top_iff.mpr fun σ _ x => ?_
      have hσ : σ.restrictScalars F ∈ H := by
        rw [← IntermediateField.fixingSubgroup_fixedField H]
        exact (IntermediateField.mem_fixingSubgroup_iff _ _).mpr fun z hz => σ.commutes ⟨z, hz⟩
      have h := ((hH hσ) (x : L) (P.valuation_le_one x)).1
      have h2 : algebraMap (𝓞 L) L (σ • x - x) = σ (x : L) - (x : L) := by
        rw [map_sub]
        rfl
      have h3 : P.valuation L (algebraMap (𝓞 L) L (σ • x - x)) < 1 := by
        rw [h2]
        exact h
      exact (HeightOneSpectrum.valuation_lt_one_iff_mem (K := L) P _).mp h3
    rw [htop, Subgroup.card_top, hcard]
  rw [w472461, he]
  exact dvd_mul_right _ _

end w387988
