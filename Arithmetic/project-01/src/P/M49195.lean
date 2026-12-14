import P.M21270

set_option autoImplicit false

open w630365 NumberField ComplexEmbedding

theorem w872523.P.w951711 : w872523.w731238 := by
  unfold w872523.w731238 w872523.w974330
  refine ⟨fun ζ hζ => ⟨ζ⁻¹, fun e => ?_⟩, fun F _ hF x hx => ?_⟩
  · obtain ⟨n, hn, w462571⟩ := hζ.exists_pow_eq_one
    have h1 : ‖e ζ‖ = 1 :=
      Complex.norm_eq_one_of_pow_eq_one (by rw [← map_pow, w462571, map_one]) hn.ne'
    rw [map_inv₀]
    exact Complex.inv_eq_conj h1
  · rcases hF with hF | hF
    · refine ⟨x, fun e => ?_⟩
      have hr := IsTotallyReal.complexEmbedding_isReal (e.comp (algebraMap F v864631))
      have h' : e x = ((hr.embedding ⟨x, hx⟩ : ℝ) : ℂ) := (hr.coe_embedding_apply ⟨x, hx⟩).symm
      first
        | rw [h', Complex.conj_ofReal]
        | (rw [h']; simp)
    · refine ⟨(IsCMField.complexConj F ⟨x, hx⟩ : v864631), fun e => ?_⟩
      have h := IsCMField.complexEmbedding_complexConj F (e.comp (algebraMap F v864631)) ⟨x, hx⟩
      first
        | exact h
        | simpa only [RingHom.comp_apply, IntermediateField.algebraMap_apply] using h
