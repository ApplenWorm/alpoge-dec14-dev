module
public import P.M94985

@[expose] public section

namespace w439130.w611278.v160468

theorem w368577 : w191792 := by
  intro hK p _ g n n' ι B S R K A _ _ _ _ _ _ _ _ 𝒟 π h hh hB
  obtain ⟨Λ, hΛ, hD⟩ := hK p B S A π h hh hB
  refine ⟨fun a => Λ (𝒟.coframe a), fun v => ?_, fun a m u v hd => ?_⟩
  · rw [← hD, 𝒟.expand, map_sum]
    simp [hΛ]
  · calc Λ (𝒟.coframe a) = Λ (∑ b, (∑ i, u i * 𝒟.w452204 b (v i)) • 𝒟.coframe b) := by
          simp [hd]
      _ = ∑ i, π (u i) ^ p * h (v i) := by
          simp_rw [Finset.sum_smul, mul_smul]
          rw [Finset.sum_comm]
          simp_rw [← Finset.smul_sum, ← 𝒟.expand, map_sum, hΛ, hD]

end w439130.w611278.v160468
