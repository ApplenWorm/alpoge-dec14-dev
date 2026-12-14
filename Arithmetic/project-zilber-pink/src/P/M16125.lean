import P.M41451
import P.M66645

set_option autoImplicit false
noncomputable section
namespace w228282
open Matrix Complex w810138 Filter Topology Set

theorem w948789 (h4 : w781981) (w376869 : w858415) : w749181 := by
  intro g r 𝔩 T₀ hN
  obtain ⟨D', Φ, Ξ, hC⟩ := w376869 g r 𝔩 T₀ hN
  have w557112 : (w676138 T₀).det ≠ 0 := (h4 g r T₀ hN.1).1
  have hcol : ∀ a j, w676138 T₀ a (Sum.inl j) = Matrix.fromRows T₀ 1 a j := fun a j => by
    simp [w676138, w073643]
  obtain ⟨𝒬, h1, h2⟩ := w854523.w302937 (w676138 T₀) w557112 T₀ hcol hC.op.1 hC.op.2.2.1 Φ Ξ hC.ind hC.w464246 hC.op.2.2.2.1
    (fun c hc => by
      obtain ⟨k, w578897, w053627⟩ := hC.rat c hc
      exact ⟨k, w578897, w053627⟩)
    (w481299 𝔩 T₀ : Set (w300491 (g + r))) (fun Δ => by
      have k := (hC.tan 0 hC.op.2.2.1).2 Δ
      rw [hC.op.2.2.2.1] at k
      exact k)
  refine ⟨𝒬, fun P hP T hT => h1 P hP T (by rw [hC.op.2.2.2.2]; exact hT), fun Δ hΔ => h2 Δ hΔ⟩

end w228282
