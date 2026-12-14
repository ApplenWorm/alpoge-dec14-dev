import P.M50120

namespace w439130.w902588

variable {k F : Type} [Field k] [Field F] [Algebra k F] [w030724 k F]

theorem w877358.v511322 (P : w877358 k F) : P.v121985 0 = 0 := by
  unfold w877358.v121985
  simp only [ZeroMemClass.zero_mem, if_true]
  unfold w877358.w600707
  have hs : {n : ℕ | ∃ h : (0 : F) ∈ P.R, (⟨0, h⟩ : P.R) ∈ (IsLocalRing.maximalIdeal P.R) ^ n} =
      Set.univ := by
    ext n
    simp only [Set.mem_univ, iff_true]
    exact ⟨P.R.zero_mem, Submodule.zero_mem _⟩
  rw [hs]
  simp

theorem Frame.w489988 (hC : w620385) (hE : w540610) (hO : w259040) (Φ : Frame k F)
    (P : w877358 k F) {z : F} (hz : P.v121985 z = 1) : Φ.D z ≠ 0 := by
  have hnc : ∀ c : k, z ≠ algebraMap k F c := by
    intro c hc
    by_cases h0 : c = 0
    · rw [hc, h0, map_zero, P.v511322] at hz
      exact absurd hz (by norm_num)
    · rw [hc, hC k F P c h0] at hz
      exact absurd hz (by norm_num)
  obtain ⟨w094225, hDz⟩ := hE k F z hnc
  intro h
  have hD := hO k F w094225 Φ.D z hDz
  rw [h, zero_smul] at hD
  have := Φ.hD
  rw [hD] at this
  simp at this

theorem Frame.w992032 (hC : w620385) (hE : w540610) (hO : w259040) (hK : w742985) (Φ : Frame k F)
    (P : w877358 k F) {z : F} (hz : P.v121985 z = 1) : Φ.D z ≠ 0 ∧ Φ.K P = -(P.v121985 (Φ.D z)) :=
  ⟨Φ.w489988 hC hE hO P hz, hK k F Φ P z hz⟩

end w439130.w902588
