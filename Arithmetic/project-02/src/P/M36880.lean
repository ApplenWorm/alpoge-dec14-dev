import P.M21824

noncomputable section
namespace w439130.v240138.w478512
open CategoryTheory AlgebraicGeometry Module IntermediateField Filter KaehlerDifferential IsLocalRing
open w285463 w285463.v861911 w285463.v296206
open w919802

theorem w079684 (h : w095361) : w399436 := by
  intro K L _ _ _ _ Φ d S W U hW w085426
  obtain ⟨γ, g⟩ := h.w762991 K L Φ d S
  obtain ⟨τ, c⟩ := h.w633247 K L Φ d S W hW
  obtain ⟨y, n, -, e⟩ := c U fun a => (w085426 a).2
  obtain ⟨m, hm, V, s, w328124, u, r⟩ := Φ.w649625 ⊤ y trivial
  obtain ⟨v, w573381⟩ := ex (w841299 n.1 u).2.1
  refine ⟨m, hm, v * γ y ^ m, γ y, size g n, by rw [map_mul, w401672 n u w573381, one_mul, map_pow], fun U' c' => ?_⟩
  obtain ⟨z, n', sp, -⟩ := c U' c'
  refine ⟨γ z, size g n', ?_⟩
  have w := mul w573381 (pow ((g y n.1).2.1 z n'.1) m)
  rw [div_pow, div_mul_div_cancel₀ (pow_ne_zero _ (w248437 (w727006 _).2.1 y))] at w
  have := (U'.valuation_le_one_iff _).2 (v049065 (n'.2 _ (r z (sp.mem_open V.2 (e w085426 ▸ w328124))).1) w)
  rwa [div_pow, ← mul_div_assoc, map_div₀, map_pow,
    div_le_one₀ (pow_pos (zero_lt_iff.2 (by simpa using (g z n'.1).1)) _)] at this

end w439130.v240138.w478512
