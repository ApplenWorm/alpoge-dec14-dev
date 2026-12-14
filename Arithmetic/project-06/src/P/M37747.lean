module
public import P.M23882
public import P.M29411
public import P.M53852

@[expose] public section

open w387988 UpperHalfPlane Matrix Real Module
open scoped MatrixGroups Classical

namespace w461327.w926895
noncomputable section

theorem w829317 : w461327.w914032 := fun p _ i y hp hy _ => by
  by_cases hi : i ≤ 4
  swap
  · exact ⟨1, p ^ 2, 0, 0, one_pos, le_rfl, fun U hU => by rcases hU.2 with h | h <;> omega⟩
  obtain ⟨a, ha0, ha⟩ := w725955
  obtain ⟨-, hW, hE, hG, hR, hS, -⟩ := w478533
  obtain ⟨w725057, hO, -, w513829, -⟩ := w793698
  have : FiniteDimensional ℚ (w613433 p) := w568799 hW hE hG hS w513829 w725057 ha ha0
  obtain ⟨M, α, β, hM, h1, h2, h3, h4, h5⟩ := w970788 (p := p) w998910 w057030
    (w694834 w998910 hW hE hG hS w513829 hR w725057 hO hp ha ha0) hi hy
  obtain ⟨d, F, z, hd, h⟩ := w181075 h3 h5
  exact ⟨_, M, _, _, by have := Fintype.card_pos (α := v463352 p); positivity, hM,
    fun U hU => w639436 h1 h2 h4 hd h hU.1⟩

end
end w461327.w926895
