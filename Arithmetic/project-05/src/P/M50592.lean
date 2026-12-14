module
public import Mathlib.RingTheory.Valuation.LocalSubring

@[expose] public section

noncomputable section
namespace w387988.w430892.w458448

theorem w792549 {K L : Type} [Field K] [Field L] [Algebra K L] (O : ValuationSubring K) :
    ∃ O' : ValuationSubring L, O'.comap (algebraMap K L) = O := by
  obtain ⟨B, hB⟩ := (O.toLocalSubring.map (algebraMap K L)).exists_le_valuationSubring
  obtain ⟨hle, hloc⟩ := LocalSubring.le_def.mp hB
  refine ⟨B, ?_⟩
  ext x
  rw [ValuationSubring.mem_comap]
  constructor
  · intro hx
    rcases O.mem_or_inv_mem x with h | h
    · exact h
    by_cases hx0 : x = 0
    · rw [hx0]; exact O.zero_mem
    have hmem : algebraMap K L x⁻¹ ∈ (O.toLocalSubring.map (algebraMap K L)).toSubring :=
      ⟨x⁻¹, h, rfl⟩
    have hu : IsUnit (Subring.inclusion hle ⟨_, hmem⟩) := by
      refine IsUnit.of_mul_eq_one ⟨algebraMap K L x, hx⟩ (Subtype.ext ?_)
      simp [Subring.inclusion, hx0]
    obtain ⟨⟨b, hb⟩, e⟩ := isUnit_iff_exists_inv.mp (hloc.map_nonunit _ hu)
    obtain ⟨z, hz, rfl⟩ := hb
    have e' : algebraMap K L (x⁻¹ * z) = 1 := by
      rw [map_mul]; exact congrArg Subtype.val e
    have hxz : z = x := by
      have := (algebraMap K L).injective (e'.trans (map_one _).symm)
      field_simp at this
      exact this
    exact hxz ▸ hz
  · intro hx
    exact hle ⟨x, hx, rfl⟩

end w387988.w430892.w458448
