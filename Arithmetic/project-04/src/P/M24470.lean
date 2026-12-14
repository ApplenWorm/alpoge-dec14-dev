import P.M33989
import P.M31108
set_option autoImplicit false

namespace w258468.w282783.W

theorem w612241 : w258468.W.w416029 := by
  intro k F _ _ _ _ d Δ m e
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
  obtain ⟨f, S, N, a1, a2, a3, w560602, w531508, w142267, a7⟩ := w552738 d Δ m e
  refine ⟨f, S, N, a1, a2, a3, w560602, w531508, w142267, fun O o γ l h => ?_⟩
  obtain ⟨b, c⟩ := a7 O (fun n => by simpa only [map_inv₀, map_natCast] using o (n : k)⁻¹) γ l h
  rintro a (s | ⟨i, rfl⟩)
  · exact b a s
  · exact c i
end w258468.w282783.W
