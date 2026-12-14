import P.M55195

namespace w439130.w906888.w487073

theorem w648151 : w029703 := by
  intro hT hV P m k N f hf ε hε
  obtain ⟨U, B, hU⟩ := hV P m k N f hf ε hε
  refine ⟨U, ((9 * B * B.factorial : ℕ) : ℝ), fun d => ?_⟩
  intro F _ _ hd φ
  have h1 := hU d F hd φ
  have h2 := hT B F
  subst hd
  simp only [v088870, w836812] at h2
  beta_reduce at h1 ⊢
  linarith

end w439130.w906888.w487073
