import P.M02276
import P.M85440

namespace w439130.w242815
open w387988

theorem w982453 : w487288 := v817492.w230105

theorem v211985 : v810778 := fun _ _ _ N h7 w376869 c x p => v817492.w973136 N h7 w376869 c x p

theorem low : w135607 := fun k L _ _ _ _ _ h g => v817492.w213923 k L h g (w165290.w559730.w850500 h)

theorem w251863 : w057554.w113691 :=
  v817492.w974215 (w897473.w562601 w897473.w165410 w897473.v394382 (w897473.w836144 w897473.v394382)).1

theorem w715048 : w189391 := by
  intro k L _ _ _ _ h
  obtain ⟨t, ht, -⟩ := h.1
  obtain ⟨B, -⟩ := w897473.w165410 k L h t ht
  obtain ⟨-, h1, -, -, h2⟩ := w897473.w836144 w897473.v394382 k L B
  let φ := (LinearMap.toSpanSingleton L _ (KaehlerDifferential.D k L B.t)).restrictScalars k
  have := FiniteDimensional.span_of_finite k (Set.finite_range B.s)
  refine Submodule.finiteDimensional_of_le (S₂ := (Submodule.span k (Set.range B.s)).map φ) fun ω hω => ?_
  obtain ⟨s, rfl⟩ := h2.2 ω
  exact ⟨s, h1 s hω, rfl⟩

end w439130.w242815
