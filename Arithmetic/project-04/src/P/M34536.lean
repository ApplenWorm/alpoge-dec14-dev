module
public import P.M75605
public import P.M91246
public import P.M15992

@[expose] public section

namespace w387988

theorem w388307 (hU : w778656) (hF : w513139) {F : Type} [Field F]
    [NumberField F] (W : WeierstrassCurve F) (hΔ : W.Δ ≠ 0) (σ : F →+* ℂ)
    (h : w188622 W σ) : w182528 W := by
  intro σ' L hL α hα
  obtain ⟨τ, hτ⟩ := w081133 σ' σ
  have hcomp : (τ : ℂ →+* ℂ).comp σ' = σ := RingHom.ext hτ
  have hm := w986654 hU hF F W W σ' α τ hΔ hΔ ⟨L, L, hL, hL, hα⟩
  rw [hcomp] at hm
  obtain ⟨L₁, L₂, h₁, h₂, hmul⟩ := hm
  have w119982 : L₂.lattice = L₁.lattice :=
    w006740 (h₂.1.trans h₁.1.symm) (h₂.2.trans h₁.2.symm)
  obtain ⟨n, hn⟩ := h L₁ h₁ (τ α) fun ω hω => w119982 ▸ hmul ω hω
  refine ⟨n, ?_⟩
  have := congrArg τ.symm hn
  simpa using this

end w387988
