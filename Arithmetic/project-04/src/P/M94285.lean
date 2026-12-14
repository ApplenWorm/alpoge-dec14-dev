module
public import P.M92254
public import P.M48360
public import P.M34536

@[expose] public section

namespace w387988

open Module

theorem w633394 (w190408 : w616097) (w513829 : w207341) :
    w228146 := by
  intro hU hF hS F _ _ W₁ W₂ p hΔ₁ w214667 hp w657095 hcong w966771 w619423
  simp only [w169197, not_forall] at w966771
  obtain ⟨σ, L₁, L₂, hL₁, hL₂, α, hα, hα0⟩ := w966771
  have hd : 0 < finrank ℚ F := Module.finrank_pos
  have w729210 : 5 ≤ p := by omega
  by_cases w672386 : w188622 W₁ σ
  · exact w339504 hU hF W₁ W₂ hΔ₁ w214667 hp w729210 hcong σ hL₁ hL₂ hα hα0 w672386
      (w619423 (w388307 hU hF W₁ hΔ₁ σ w672386))
  · exact w074051 hU hF hS w190408 w513829 W₁ W₂ hΔ₁ w214667 hp w657095 hcong σ hL₁ hL₂ hα hα0 w672386

end w387988
