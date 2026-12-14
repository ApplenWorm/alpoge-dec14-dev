import P.M51124

namespace w439130.E.w735106

theorem w686411 : w948928 := by
  intro ι κ φ _ _ _ n s k hι hκ hφ hn hnk hsk
  have hk : 1 ≤ k := by omega
  have w809874 : k ^ 2 ≤ k ^ 8 := Nat.pow_le_pow_right hk (by norm_num)
  have h12 : k ≤ k ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_left k hk
  have w963968 : s * Fintype.card φ ≤ k ^ 2 := by rw [sq]; exact Nat.mul_le_mul hsk hφ
  simp only [w093005, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, hk⟩ <;> nlinarith

end w439130.E.w735106
