module
public import P.M74964

@[expose] public section

namespace w387988.w224247

open Polynomial IsDedekindDomain NumberField IsLocalRing WeierstrassCurve

variable (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] {K : Type*}
  [Field K] [Algebra R K] [IsFractionRing R K]

lemma w191056 (W : WeierstrassCurve K) [IsMinimal R W]
    (C : VariableChange K) [IsIntegral R (C • W)] :
    HeightOneSpectrum.valuation K (IsDiscreteValuationRing.maximalIdeal R) (C • W).Δ ≤
      HeightOneSpectrum.valuation K (IsDiscreteValuationRing.maximalIdeal R) W.Δ := by
  have h := IsMinimal.val_Δ_maximal (R := R) (W := W)
  have hle : valuation_Δ_aux R (C • W) ≤ valuation_Δ_aux R ((1 : VariableChange K) • W) := by
    rcases le_total (valuation_Δ_aux R ((1 : VariableChange K) • W))
      (valuation_Δ_aux R (C • W)) with h1 | h1
    · exact h.2 ‹_› h1
    · exact h1
  rw [one_smul] at hle
  have h2 := Subtype.coe_le_coe.mpr hle
  rwa [valuation_Δ_aux_eq_of_isIntegral, valuation_Δ_aux_eq_of_isIntegral] at h2

lemma w622060 (W : WeierstrassCurve K) [IsMinimal R W] [W.IsElliptic]
    (C : VariableChange K) [IsMinimal R (C • W)] :
    HeightOneSpectrum.valuation K (IsDiscreteValuationRing.maximalIdeal R) (C.u : K) = 1 := by
  set v := HeightOneSpectrum.valuation K (IsDiscreteValuationRing.maximalIdeal R)
  have : IsIntegral R (C⁻¹ • C • W) := by rw [inv_smul_smul]; infer_instance
  have h1 := w191056 R W C
  have h2 := w191056 R (C • W) C⁻¹
  rw [inv_smul_smul] at h2
  have heq := le_antisymm h1 h2
  rw [variableChange_Δ, map_mul, map_pow] at heq
  have hΔ : v W.Δ ≠ 0 := (Valuation.ne_zero_iff v).mpr W.isUnit_Δ.ne_zero
  have w462571 : v ((C.u⁻¹ : Kˣ) : K) ^ 12 = 1 := mul_right_cancel₀ hΔ (by rw [heq, one_mul])
  have hinv : v ((C.u⁻¹ : Kˣ) : K) = 1 := le_antisymm
    ((pow_le_one_iff (by norm_num)).mp w462571.le) ((one_le_pow_iff (by norm_num)).mp w462571.ge)
  rwa [Units.val_inv_eq_inv_val, map_inv₀, inv_eq_one] at hinv

lemma w010361 (x : Kˣ)
    (hx : HeightOneSpectrum.valuation K (IsDiscreteValuationRing.maximalIdeal R) (x : K) = 1) :
    ∃ u : Rˣ, algebraMap R K u = x := by
  obtain ⟨a, ha⟩ := IsDiscreteValuationRing.exists_lift_of_le_one (A := R) hx.le
  obtain ⟨b, hb⟩ := IsDiscreteValuationRing.exists_lift_of_le_one (A := R)
    (x := ((x⁻¹ : Kˣ) : K)) (by rw [Units.val_inv_eq_inv_val, map_inv₀, hx, inv_one])
  have hab : a * b = 1 := IsFractionRing.injective R K (by rw [map_mul, ha, hb, map_one, Units.mul_inv])
  exact ⟨⟨a, b, hab, by rw [mul_comm]; exact hab⟩, ha⟩

theorem w875788 (W : WeierstrassCurve K) [IsMinimal R W]
    [W.IsElliptic] (C : VariableChange K) [IsMinimal R (C • W)] :
    (∃ C' : VariableChange (ResidueField R), (C • W).reduction R = C' • W.reduction R) ∧
    ((C • W).HasGoodReduction R ↔ W.HasGoodReduction R) ∧
    ((C • W).HasMultiplicativeReduction R ↔ W.HasMultiplicativeReduction R) := by
  set v := HeightOneSpectrum.valuation K (IsDiscreteValuationRing.maximalIdeal R)
  have hu1 : v (C.u : K) = 1 := w622060 R W C
  have w457044 : v ((C.u⁻¹ : Kˣ) : K) = 1 := by rw [Units.val_inv_eq_inv_val, map_inv₀, hu1, inv_one]
  have hΔ : v (C • W).Δ = v W.Δ := by rw [variableChange_Δ, map_mul, map_pow, w457044, one_pow, one_mul]
  have hc₄ : v (C • W).c₄ = v W.c₄ := by
    rw [variableChange_c₄, map_mul, map_pow, w457044, one_pow, one_mul]
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨u, hu⟩ := w010361 R C.u hu1
    obtain ⟨w954241, w784561⟩ := variableChange_integral_of_u_integral (R := R) (W := W) (W' := C • W)
      (CK := C) rfl hu
    have hI : integralModel R (C • W) = w954241 • integralModel R W := by
      apply map_injective (IsFractionRing.injective R K)
      change (integralModel R (C • W)).baseChange K = (w954241 • integralModel R W).map (algebraMap R K)
      rw [← map_variableChange]
      change (integralModel R (C • W)).baseChange K =
        w954241.baseChange K • (integralModel R W).baseChange K
      rw [baseChange_integralModel_eq, w784561, baseChange_integralModel_eq]
    refine ⟨w954241.map (residue R), ?_⟩
    rw [reduction, reduction, hI, map_variableChange]
  · rw [hasGoodReduction_iff, hasGoodReduction_iff, hΔ]
    exact ⟨fun h ↦ ⟨‹_›, h.2⟩, fun h ↦ ⟨‹_›, h.2⟩⟩
  · rw [hasMultiplicativeReduction_iff, hasMultiplicativeReduction_iff, hΔ, hc₄]
    exact ⟨fun h ↦ ⟨‹_›, h.2⟩, fun h ↦ ⟨‹_›, h.2⟩⟩

theorem w592101 (W : WeierstrassCurve K) [WeierstrassCurve.IsMinimal R W] [W.IsElliptic] :
    (∃ C : WeierstrassCurve.VariableChange (ResidueField R),
      (W.minimal R).reduction R = C • W.reduction R) ∧
    ((W.minimal R).HasGoodReduction R ↔ W.HasGoodReduction R) ∧
    ((W.minimal R).HasMultiplicativeReduction R ↔ W.HasMultiplicativeReduction R) := by
  have : IsMinimal R ((W.exists_isMinimal R).choose • W) := (W.exists_isMinimal R).choose_spec
  exact w875788 R W (W.exists_isMinimal R).choose

end w387988.w224247
