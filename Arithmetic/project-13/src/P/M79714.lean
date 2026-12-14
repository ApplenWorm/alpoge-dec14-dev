import P.M44110

open scoped NNReal BigOperators
noncomputable section
namespace w439130.E.v208099.w727035.w022983
open w357961 w357961.w075803 w903466 w439130.E w439130.E.v208099

theorem w157095 : w878525 := by
  intro _ _ hT
  intro A d n S σ _ _ Z a y e p m h
  obtain ⟨B, hB, hq⟩ := hT S Z _ y e p m h
  refine ⟨B, hB, fun P hP w982678 E hE => ?_⟩
  have h1 := hq P hP w982678 E hE
  have hm : (S.ζ P E a).v463997 = 0 := (S.w870895 P hP).mean E a hE.1
  have hc : (S.ζ P E a).w219048 = S.ζ P E a := by
    simp only [w560912.w219048, hm, neg_zero, w560912.w352774]
  dsimp only at h1 ⊢
  rwa [hc] at h1

theorem w895400 : w819926 := by
  intro hV _
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hComp, -, -,
      -⟩ := hV
  intro A d n S σ _ _ τ _ _ i Z a y e p m h ha
  obtain ⟨B, hB, hq⟩ := h
  refine ⟨B, hB, fun P hP w982678 E hE => ?_⟩
  have w745764 := hComp _ Z E p hE i
  have h1 := hq P hP w982678 (E ∘ i) w745764
  dsimp only at h1 ⊢
  rwa [(S.w870895 P hP).sub E i a hE.1 ha]

theorem w072560 : w437320 := by
  intro _ _
  intro A d n S σ _ _ Z a y e p m ξ h
  obtain ⟨B, hB, hq⟩ := h
  refine ⟨B, hB, fun P hP w982678 E hE => ?_⟩
  have h1 := hq P hP w982678 E hE
  dsimp only at h1 ⊢
  rw [v746865.w817772, (S.w870895 P hP).smul E ξ a hE.1, w903466.v039638]
  exact mul_le_mul_of_nonneg_left h1 ξ.coe_nonneg

theorem w563959 : w041233 := by
  intro _ _
  intro A d n S σ _ _ Z a y e p m h
  obtain ⟨B, hB, hq⟩ := h
  refine ⟨B, hB, fun P hP w982678 E hE => ?_⟩
  have h1 := hq P hP w982678 E hE
  have h2 := S.w305471 P hP E a hE.1
  dsimp only at h1 ⊢
  calc dist (A.w420401 P y) (S.ζ' P E a)
      ≤ dist (A.w420401 P y) (S.ζ P E a) + dist (S.ζ P E a) (S.ζ' P E a) := dist_triangle _ _ _
    _ ≤ e + S.w417174 * ∑ x, (a x : ℝ) := by rw [dist_comm (S.ζ P E a)]; linarith

end w439130.E.v208099.w727035.w022983
