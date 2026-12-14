module
public import P.M13684

@[expose] public section

noncomputable section

namespace w439130.w611278

theorem w138199 : w642871 := by
  intro w713276 g M hM τ hτ L _ i F _ _ ρ hρ O
  obtain ⟨b, -, hb⟩ := Finset.exists_max_image Finset.univ
    (fun c => O.valuation (w944897 hM ρ c)) ⟨w450659 hM, Finset.mem_univ _⟩
  refine ⟨b, fun c => ?_⟩
  have h0 : w944897 hM ρ b ≠ 0 := w713276 g M hM τ hτ L i F ρ hρ b
  have hpos : 0 < O.valuation (w944897 hM ρ b) :=
    zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr h0)
  rw [← O.valuation_le_one_iff, map_div₀, div_le_one₀ hpos]
  exact hb c (Finset.mem_univ c)

end w439130.w611278
