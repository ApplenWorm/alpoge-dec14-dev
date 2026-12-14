import P.M96061

namespace w439130.w733592.w259096

private noncomputable def w463508 {L : Type} [Field L] (w720879 : ValuationSubring L) (y : L) :
    (w720879.ValueGroup)ˣ := by
  classical
  exact if hy : y = 0 then 1 else Units.mk0 (w720879.valuation y) ((map_ne_zero _).mpr hy)

private lemma w180193 {L : Type} [Field L] (w720879 : ValuationSubring L) {y : L} (hy : y ≠ 0) :
    (w463508 w720879 y : w720879.ValueGroup) = w720879.valuation y := by
  simp [w463508, hy]

theorem w553231 {L : Type} [Field L] (w720879 : ValuationSubring L) {x : L} (hx : x ≠ 0)
    (w573381 : w720879.valuation x ≠ 1) : ∃ l : L → ℚ, w030926 w720879 l ∧ l x ≠ 0 := by
  let g : Additive (w720879.ValueGroup)ˣ := Additive.ofMul (w463508 w720879 x)
  have hi : Function.Injective (zmultiplesHom _ g) := by
    refine (injective_iff_map_eq_zero _).mpr fun n hn => ?_
    have h1 : (w463508 w720879 x) ^ n = 1 := congrArg Additive.toMul hn
    have h2 : (w720879.valuation x) ^ n = 1 := by
      rw [← w180193 w720879 hx, ← Units.val_zpow_eq_zpow_val, h1, Units.val_one]
    exact (zpow_eq_one_iff_right₀ zero_le w573381).mp h2
  obtain ⟨f, hf⟩ := (Module.Baer.of_divisible ℚ).extension_property_addMonoidHom _ hi
    (Int.castAddHom ℚ)
  refine ⟨fun y => f (Additive.ofMul (w463508 w720879 y)), ⟨fun y z hy hz => ?_, fun y hy => ?_⟩, ?_⟩
  · have : w463508 w720879 (y * z) = w463508 w720879 y * w463508 w720879 z := by
      ext
      simp [w180193 w720879 (mul_ne_zero hy hz), w180193 w720879 hy, w180193 w720879 hz]
    simp only [this, ofMul_mul, map_add]
  · have : w463508 w720879 y = 1 := by
      by_cases hy0 : y = 0
      · simp [w463508, hy0]
      · ext
        simp [w180193 w720879 hy0, hy]
    simp [this]
  · have := DFunLike.congr_fun hf 1
    simp only [AddMonoidHom.coe_comp, Function.comp_apply, zmultiplesHom_apply, one_smul,
      Int.coe_castAddHom, Int.cast_one] at this
    simp [g, this]

theorem v883496 {K L : Type} [Field K] [Field L] [Algebra K L] (O : ValuationSubring K) :
    ∃ w720879 : ValuationSubring L, ∀ x : K, algebraMap K L x ∈ w720879 ↔ x ∈ O := by
  obtain ⟨B, hle, hloc⟩ := (O.toLocalSubring.map (algebraMap K L)).exists_le_valuationSubring
  refine ⟨B, fun x => ⟨fun hx => ?_, fun hx => hle ⟨x, hx, rfl⟩⟩⟩
  by_contra w538510
  have hx0 : x ≠ 0 := by rintro rfl; exact w538510 O.zero_mem
  have hinv : x⁻¹ ∈ O := (O.mem_or_inv_mem x).resolve_left w538510
  let y : (O.toLocalSubring.map (algebraMap K L)).toSubring :=
    ⟨algebraMap K L x⁻¹, ⟨x⁻¹, hinv, rfl⟩⟩
  have hy : IsUnit (Subring.inclusion hle y) := by
    refine isUnit_iff_exists_inv.mpr ⟨⟨algebraMap K L x, hx⟩, Subtype.ext ?_⟩
    change algebraMap K L x⁻¹ * algebraMap K L x = 1
    rw [← map_mul, inv_mul_cancel₀ hx0, map_one]
  obtain ⟨⟨z, w, hw, rfl⟩, hz⟩ := isUnit_iff_exists_inv.mp (hloc.map_nonunit y hy)
  have : algebraMap K L x⁻¹ * algebraMap K L w = 1 := congrArg Subtype.val hz
  rw [← map_mul, ← map_one (algebraMap K L), (algebraMap K L).injective.eq_iff,
    inv_mul_eq_iff_eq_mul₀ hx0, mul_one] at this
  exact w538510 (this ▸ hw)

end w439130.w733592.w259096
