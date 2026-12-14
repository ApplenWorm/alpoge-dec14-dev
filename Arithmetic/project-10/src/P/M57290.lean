module
public import P.M91306

@[expose] public section

namespace w387988

open w351061 Real CongruenceSubgroup

private theorem w561284 (W : WeierstrassCurve ℤ) :
    w019674 (W.map (Int.castRingHom ℂ)) =
      max (|(W.map (Int.castRingHom ℝ)).c₄| ^ 3) ((W.map (Int.castRingHom ℝ)).c₆ ^ 2) := by
  simp only [w019674, WeierstrassCurve.map_c₄, WeierstrassCurve.map_c₆, Int.coe_castRingHom,
    Complex.norm_intCast, sq_abs]

private theorem w516932 (W : WeierstrassCurve ℤ) (hΔ : W.Δ ≠ 0) :
    0 < w019674 (W.map (Int.castRingHom ℂ)) := by
  rw [w561284]
  simp only [WeierstrassCurve.map_c₄, WeierstrassCurve.map_c₆, Int.coe_castRingHom]
  by_cases h4 : W.c₄ = 0
  · have w911673 : W.c₆ ≠ 0 := by
      intro w911673
      apply hΔ
      have h := W.c_relation
      rw [h4, w911673] at h
      norm_num at h
      exact h
    have w458281 : (W.c₆ : ℝ) ≠ 0 := by exact_mod_cast w911673
    exact lt_max_of_lt_right (by positivity)
  · have w110434 : (W.c₄ : ℝ) ≠ 0 := by exact_mod_cast h4
    exact lt_max_of_lt_left (pow_pos     (abs_pos.mpr w110434) 3)

private theorem w552197 (w586463 : w516861) (hSP : w023566)
    {W : WeierstrassCurve ℤ} {L : PeriodPair} (hΔ : W.Δ ≠ 0)
    (hL : w266749 (W.map (Int.castRingHom ℂ)) L) {Ω : ℝ}
    (w976298 : Ω = w822358 (W.map (Int.castRingHom ℝ)) ∨ ∃ ω ∈ L.lattice, ω ≠ 0 ∧ Ω = ‖ω‖) :
    1 / 3 ≤ w019674 (W.map (Int.castRingHom ℂ)) ^ (1 / 12 : ℝ) * Ω := by
  have w871604 := w516932 W hΔ
  set S := w019674 (W.map (Int.castRingHom ℂ)) with hS
  have w432456 : 0 < S ^ (1 / 12 : ℝ) := Real.rpow_pos_of_pos w871604 _
  have hneg : S ^ (-(1 / 12 : ℝ)) = (S ^ (1 / 12 : ℝ))⁻¹ := Real.rpow_neg w871604.le _
  have w800715 : 1 / 3 * (S ^ (1 / 12 : ℝ))⁻¹ ≤ Ω := by
    rcases w976298 with rfl | ⟨ω, hω, w038838, rfl⟩
    · have w844863 : (W.map (Int.castRingHom ℝ)).Δ ≠ 0 := by
        rw [WeierstrassCurve.map_Δ]
        simpa using hΔ
      have h := w586463 _ w844863
      rwa [← w561284 W, ← hS, hneg] at h
    · have h := hSP _ L hL ω hω w038838
      rw [hneg] at h
      have hinv : 0 ≤ (S ^ (1 / 12 : ℝ))⁻¹ := inv_nonneg.mpr w432456.le
      linarith
  calc (1 / 3 : ℝ) = S ^ (1 / 12 : ℝ) * (1 / 3 * (S ^ (1 / 12 : ℝ))⁻¹) := by
        rw [mul_left_comm, mul_inv_cancel₀ w432456.ne', mul_one]
    _ ≤ S ^ (1 / 12 : ℝ) * Ω := mul_le_mul_of_nonneg_left w800715 w432456.le

theorem w876750 : w898468 := by
  intro w998263 hCoeff w313618 w586463 hSP r δ hδ
  obtain ⟨C, hC⟩ := w313618 r δ hδ
  refine ⟨3 * max C 0, ?_⟩
  intro W L M f G θ w124573 hG hadm Ω w976298
  obtain ⟨hΔ, w159613, hL, hM, hf⟩ := w124573
  have hE := w998263 W hΔ w159613
  have hbound := hC M f _ G θ hM hf hE.2.1 (hCoeff W _ hE) hG hadm
  have w235963 := w552197 w586463 hSP hΔ hL w976298
  have w624089 : 0 ≤ (M : ℝ) ^ (θ + δ) := Real.rpow_nonneg (Nat.cast_nonneg M) _
  have hK : 0 ≤ 3 * max C 0 * (M : ℝ) ^ (θ + δ) :=
    mul_nonneg (mul_nonneg (by norm_num) (le_max_right C 0)) w624089
  calc ‖iteratedDeriv r G 1‖ ≤ C * (M : ℝ) ^ (θ + δ) := hbound
    _ ≤ max C 0 * (M : ℝ) ^ (θ + δ) := mul_le_mul_of_nonneg_right (le_max_left C 0) w624089
    _ = 3 * max C 0 * (M : ℝ) ^ (θ + δ) * (1 / 3) := by ring
    _ ≤ 3 * max C 0 * (M : ℝ) ^ (θ + δ) *
          (w019674 (W.map (Int.castRingHom ℂ)) ^ (1 / 12 : ℝ) * Ω) :=
        mul_le_mul_of_nonneg_left w235963 hK
    _ = _ := by ring

end w387988
