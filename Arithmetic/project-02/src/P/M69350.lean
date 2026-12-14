import P.M82316

namespace w439130.w902588.w984841

open Module Polynomial IntermediateField
open scoped NNReal Classical

theorem w560496 : w183397 := by
  intro L Ω F _ _ _ _ _ b hb w z
  have one : w549286 b w z → w z = 1 := fun h => by simpa using (h 0).2
  refine ⟨fun hw => ⟨fun h => ⟨(one h).le, fun l hl => ?_⟩, fun h c => ⟨hw c, ?_⟩⟩, fun h => ⟨one h,
    fun c => ⟨(h c).1, ?_⟩, fun c hc => ?_, fun u e hu he c => ⟨(h c).1, ?_⟩⟩⟩
  · rw [(h _).2] at hl
    exact absurd (le_max_left _ _) hl.not_ge
  · rcases le_or_gt (b c) 1 with hc | hc
    · obtain ⟨l, hl⟩ := hb.residue c hc
      rw [max_eq_left hc]
      refine le_antisymm (w.map_sub_le h.1 (by rwa [hw])) (not_lt.1 fun hh => h.2 l ?_)
      simpa using w.map_add_lt hh ((hw _).trans_lt hl)
    · rw [max_eq_right hc.le, w.map_sub_eq_of_lt_right (by rw [hw]; exact h.1.trans_lt hc), hw]
  · have z0 : z ≠ 0 := fun h0 => by simpa [h0] using one h
    by_cases hc : c = 0
    · simp [hc, one h]
    · have : z⁻¹ - algebraMap Ω F c = -algebraMap Ω F c * (z - algebraMap Ω F c⁻¹) * z⁻¹ := by
        have : algebraMap Ω F c ≠ 0 := by simpa using hc
        rw [map_inv₀]; field_simp; ring
      rw [this, map_mul, map_mul, map_inv₀ w z, one h, (h _).2, Valuation.map_neg, (h c).1, inv_one, mul_one, mul_max,
        mul_one, map_inv₀, mul_inv_cancel₀ (by simpa using hc), max_comm]
  · have := (h c).2
    rw [hc, sub_self, map_zero] at this
    exact absurd (this ▸ le_max_left _ _ : (1 : ℝ≥0) ≤ 0) (by simp)
  · have u0 : algebraMap Ω F u ≠ 0 := (_root_.map_ne_zero _).2 fun h0 => by simp [h0] at hu
    have : algebraMap Ω F u * z + algebraMap Ω F e - algebraMap Ω F c =
        algebraMap Ω F u * (z - algebraMap Ω F ((c - e) / u)) := by
      rw [map_div₀, map_sub]; field_simp; ring
    rw [this, map_mul, (h u).1, (h _).2, map_div₀, hu, one_mul, div_one]
    rcases le_or_gt (b c) 1 with hc | hc
    · rw [max_eq_left hc, max_eq_left (b.map_sub_le hc he)]
    · rw [b.map_sub_eq_of_lt_left (he.trans_lt hc)]

end w439130.w902588.w984841
