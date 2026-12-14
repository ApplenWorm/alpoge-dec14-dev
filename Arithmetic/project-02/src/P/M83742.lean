module
public import P.M47693
public import P.M72210

@[expose] public section

noncomputable section
namespace w387988.w430892

theorem w898725 : w683042 := by
  intro hF k _ r ι ρ hρ T hT t X
  obtain ⟨r₁, n₁, ρ₁, T₁, X₁, φ₁, w784983, hT₁, hφ₁, hX₁⟩ := X.v189658 hρ hT
  obtain ⟨r', n, ρ', T', φ, o, e, ω, h, w694965, hφ, h0, hΛ, hmo⟩ := X₁.w665258 hF w784983 hT₁ hX₁
  refine ⟨r', n, ρ', T', fun R _ _ => (φ₁ R).trans (φ R), o, e, ω, h, w694965, ?_, h0, hΛ, hmo⟩
  intro R S _ _ _ _ f P
  simp only [AddEquiv.trans_apply, hφ₁, hφ]

end w387988.w430892
