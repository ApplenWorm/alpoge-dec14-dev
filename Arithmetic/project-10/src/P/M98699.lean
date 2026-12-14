module
public import P.M02563
public import P.M89336

@[expose] public section

namespace w439130.w966260.w930355
open NumberField IsDedekindDomain w439130.w966260.Core w439130.w966260.w738162

theorem w868507 {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (w : w682678 L)
    (g : L ≃ₐ[ℚ] L) (hg : w827422 w g) : g ∈ w087148 w := by
  intro x
  have h2 := hg _ (w.valuation_le_one (K := L) x)
  have e : g (algebraMap (𝓞 L) L x) - algebraMap (𝓞 L) L x = algebraMap (𝓞 L) L (g • x - x) := by
    rw [map_sub]; rfl
  rw [e] at h2
  exact (HeightOneSpectrum.valuation_lt_one_iff_mem (K := L) w _).mp h2

theorem w531579 : w173050 := by
  intro L F _ _ _ _ _ σ w P q γ w257393 hgen w107972 y
  letI : Algebra F L := σ.toRingHom.toAlgebra
  haveI : IsScalarTower ℚ F L := IsScalarTower.of_algebraMap_eq fun x => (σ.commutes x).symm
  haveI : FiniteDimensional F L := Module.Finite.of_restrictScalars_finite ℚ F L
  haveI : IsGalois F L := IsGalois.tower_top_of_isGalois ℚ F L
  haveI : IsGaloisGroup (L ≃ₐ[F] L) (𝓞 F) (𝓞 L) :=
    IsGaloisGroup.of_isFractionRing (L ≃ₐ[F] L) (𝓞 F) (𝓞 L) F L
  have hlo : P.asIdeal = w.asIdeal.under (𝓞 F) := by
    ext z
    change _ ↔ algebraMap (𝓞 F) (𝓞 L) z ∈ w.asIdeal
    have e : σ (algebraMap (𝓞 F) F z) = algebraMap (𝓞 L) L (algebraMap (𝓞 F) (𝓞 L) z) := by
      rw [← IsScalarTower.algebraMap_apply (𝓞 F) (𝓞 L) L, IsScalarTower.algebraMap_apply (𝓞 F) F L]; rfl
    rw [← HeightOneSpectrum.valuation_lt_one_iff_mem (K := F) P z,
      ← HeightOneSpectrum.valuation_lt_one_iff_mem (K := L) w, w107972, e]
  haveI : w.asIdeal.LiesOver P.asIdeal := ⟨hlo⟩
  have w472461 := w844979 w P (q : F)
  rw [map_natCast, w768599 w q w257393, w382062] at w472461
  have hcard : Nat.card (w.asIdeal.inertia (L ≃ₐ[F] L)) = P.asIdeal.ramificationIdx' w.asIdeal := by
    rw [Ideal.ramificationIdx'_eq_ramificationIdx P.asIdeal w.asIdeal P.ne_bot,
      ← Ideal.ramificationIdxIn_eq_ramificationIdx P.asIdeal w.asIdeal (L ≃ₐ[F] L),
      ← Ideal.card_inertia_eq_ramificationIdxIn (G := L ≃ₐ[F] L) P.asIdeal w.asIdeal]
  have he : (P.asIdeal.ramificationIdx' w.asIdeal : ℤ) ≠ 0 := by
    exact_mod_cast Ideal.IsDedekindDomain.ramificationIdx'_ne_zero_of_liesOver w.asIdeal P.ne_bot
  let ρ : (L ≃ₐ[F] L) →* (L ≃ₐ[ℚ] L) :=
    { toFun := fun g => g.restrictScalars ℚ, map_one' := rfl, map_mul' := fun _ _ => rfl }
  have hρ : Function.Injective ρ := AlgEquiv.restrictScalars_injective ℚ
  let J := (w.asIdeal.inertia (L ≃ₐ[F] L)).map ρ
  have w988594 : J ≤ Subgroup.zpowers γ := by
    rintro _ ⟨g, hg, rfl⟩
    exact hgen.2 _ (w669818 w _ fun x => hg x)
  have w750698 : Subgroup.zpowers γ = w087148 w :=
    le_antisymm ((Subgroup.zpowers_le).mpr (w868507 w γ hgen.1))
      fun g hg => hgen.2 g (w669818 w g hg)
  have w230147 : Nat.card (Subgroup.zpowers γ) = Nat.card (w087148 w) := by rw [w750698]
  haveI : (J.subgroupOf (Subgroup.zpowers γ)).Normal := Subgroup.normal_of_comm _
  have hidx := Subgroup.card_mul_index (J.subgroupOf (Subgroup.zpowers γ))
  rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe w988594).toEquiv, Subgroup.card_map_of_injective hρ, hcard,
    w230147] at hidx
  have hk : (v121985 P (q : F)).toNat = (J.subgroupOf (Subgroup.zpowers γ)).index := by
    have h1 : v121985 P (q : F) = ((J.subgroupOf (Subgroup.zpowers γ)).index : ℤ) := by
      refine mul_left_cancel₀ he ?_
      rw [v121985, ← w472461, ← hidx]
      push_cast; ring
    rw [h1, Int.toNat_natCast]
  have hmem := Subgroup.pow_index_mem (J.subgroupOf (Subgroup.zpowers γ))
    (⟨γ, Subgroup.mem_zpowers γ⟩ : Subgroup.zpowers γ)
  rw [Subgroup.mem_subgroupOf, Subgroup.coe_pow] at hmem
  obtain ⟨g, -, hg⟩ := Subgroup.mem_map.mp hmem
  rw [hk, ← hg]
  exact g.commutes y

end w439130.w966260.w930355
