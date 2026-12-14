import Mathlib
import P.M17692
import P.M80857
set_option autoImplicit false

theorem w810138.w231670.w407681 : w810138.v011509 → w810138.v824674 := by
  intro hA2 g M 𝒯 hL
  obtain ⟨-, -, -, w713276, -⟩ := hA2 g M 𝒯 hL
  obtain ⟨-, -, c, c', η, -, -, -, -, -, hB⟩ := hL
  exact ⟨w713276, hB.w344779, fun x _ hT hP => hB.image x hT hP⟩
