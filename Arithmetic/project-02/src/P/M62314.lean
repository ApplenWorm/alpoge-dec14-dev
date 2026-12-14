import P.M69035

open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w731238.w893160
open w357961 w357961.w560388 w357961.w560388.w779380 w357961.w560388.w846893 w439130.w906888
open w357961.w080701 (w702044)

theorem w422206 : w843491 := by
  intro ι _ _ dep p _ Ω κ X P D m hch ok w469651
  obtain ⟨π, e, χ, hd, w574495, hl⟩ := hch p dep
  obtain ⟨ϱ, ν, hν, w592256⟩ := hl _ D m.a.T m.a.rep fun I β => m.v036057 w469651 I β
  have hΔ : 0 < P.Δ := pos_of_mul_pos_right (by linarith [ok.w641148]) ok.ε_pos.le
  have w595136 : 0 < P.N := pos_of_mul_pos_right (by linarith [ok.w339360]) ok.ε_pos.le
  have hN : P.N ≤ p := by linarith [ok.w492416]
  obtain ⟨μ, hμ⟩ := w611122.w373096 (K := w702044 p) ν fun β β' =>
    w611122.w864581 m.a.rep (hν.w870149 β) (hν.w870149 β')
  obtain ⟨b, hb⟩ := w611122.v059528 (π P.N) {a | w935783 p 1 a < P.N} (hd.surj P.N hN)
    ((hd.ker P.N hN).trans (congrArg (MvPolynomial.restrictSupport _) (Set.ext fun a => (not_lt (b := P.N)).symm)))
  exact ⟨⟨π, e, ϱ, μ, hd, (funext hμ).symm ▸ hν, b, hb⟩, χ, w574495, w592256⟩

end w439130.w906888.w731238.w893160
