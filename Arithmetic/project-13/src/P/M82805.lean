import P.M39488
import P.M64616

open scoped NNReal BigOperators
namespace w439130.E.v902892.w727035.w024444
open w357961 w357961.w075803 w903466 w439130.E w439130.E.v208099 w439130.E.v902892

theorem w911406 : w945250 := by
  intro _hV w255325 w377546 hF
  obtain ⟨-, -, -, -, w674138, -, w188411, -, w791115⟩ := hF
  intro A σ _ _ Z α γ y ρ k H N π' F d n S b C J t a e p m s hN hB hn hαγ hL hy hR ha hI hk hH hρ
      hD hs w082701
  obtain ⟨w532320, w666504⟩ := hk
  have w846707 : (0 : ℝ) ≤ t := by
    have h1 := hB.w115822.2.1
    have h2 : (0 : ℝ) ≤ n := n.cast_nonneg
    linarith
  exact w996690.v537254 F S b C J t t a e p m s hN hB w846707 le_rfl ha w532320 w666504 hH hρ hD w082701
    (w791115 n S.κ _ _ S.w963999 hI).2
    (w674138 F S s hy hs).2.2.2
    (fun T hT hp => (w188411 F S s a e p m T hn hαγ hL hy hR hI w532320 hp hs hT).1)

end w439130.E.v902892.w727035.w024444
