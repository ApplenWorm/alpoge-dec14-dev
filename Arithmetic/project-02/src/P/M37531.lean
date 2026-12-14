import P.M83051
import P.M32220

namespace w439130.w902588

theorem w218137 : w765136 := by
  intro hO k F _ _ _ _ Φ Ψ P f
  unfold Frame.v163401
  congr 1
  have h1 := hO k F Ψ.D Φ.D Ψ.x Ψ.hD
  have h2 := hO k F Φ.D Ψ.D Φ.x Φ.hD
  have ha : Φ.D P.v901826 = Φ.D Ψ.x * Ψ.D P.v901826 := by
    conv_lhs => rw [h1]
    rfl
  have hb : Ψ.D Φ.x * Φ.D Ψ.x = 1 := by
    have := Ψ.hD
    conv_lhs at this => rw [h2]
    exact this
  have w713276 : Φ.D Ψ.x ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hb; exact zero_ne_one hb
  have hc : Ψ.D Φ.x = (Φ.D Ψ.x)⁻¹ := eq_inv_of_mul_eq_one_left hb
  rw [ha, hc]
  ring

end w439130.w902588
