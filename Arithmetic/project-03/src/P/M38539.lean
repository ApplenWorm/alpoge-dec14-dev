module

public import P.M01925

@[expose] public section

noncomputable section

namespace w439130.w611278

private theorem w806971 {K W : Type*} [Field K] [AddCommGroup W]
    [Module K W] {n : ℕ} (a J : Fin n → K) (w : Fin n → W) (ω : W)
    (hw : ∀ k, w k = J k • ω) (hsum : ∑ k, a k * J k = 1) : ω = ∑ k, a k • w k := by
  simp_rw [hw, smul_smul, ← Finset.sum_smul, hsum, one_smul]

theorem w222770 : w523923 := by
  intro w328260 g
  obtain ⟨M₀, w140021, h⟩ := w328260 g
  refine ⟨M₀, w140021, fun M hM hdvd τ hτ L _ _ i y hy F _ _ ρ hρ m hm b => ?_⟩
  obtain ⟨n, a, J, I, hk, hsum⟩ := h M hM hdvd τ hτ L i y hy F ρ hρ m hm b
  exact ⟨n, a, I, fun k => (hk k).1,
    w806971 a J _ _ (fun k => (hk k).2.2) hsum⟩

end w439130.w611278
