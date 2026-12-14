import P.M44110

namespace w439130.E.v208099.w727035.w112248
open w439130.E w439130.E.v208099

theorem w221669 : w633474 := by
  intro hV _ A d n S σ _ _ τ _ _ Z Y v y e p m m' Φ hT hM
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hH, -⟩ := hV
  obtain ⟨B, hB, hT⟩ := hT
  obtain ⟨B', hB', hM⟩ := hM
  refine ⟨B ∪ B', ?_, fun P hP w982678 E hE => ?_⟩
  · calc ((B ∪ B').card : ℝ) ≤ (B.card : ℝ) + B'.card := by exact_mod_cast Finset.card_union_le _ _
      _ ≤ m + m' := add_le_add hB hB'
  · rw [Finset.mem_union, not_or] at w982678
    obtain ⟨hs, hc⟩ := hM P hP w982678.2
    exact hT P hP w982678.1 _ (hH _ Z E p Y (Φ P) hE hs hc)

end w439130.E.v208099.w727035.w112248
