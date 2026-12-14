module
public import P.M91382
public import P.M05836

@[expose] public section

namespace w387988

open WeierstrassCurve WeierstrassCurve.Affine

variable {W₁ W₂ : WeierstrassCurve ℂ} {L₁ L₂ : PeriodPair} {p : ℕ} [Fact p.Prime]
  {e₁ : (Fin 2 → ZMod p) →+ W₁.toAffine.Point} {e₂ : (Fin 2 → ZMod p) →+ W₂.toAffine.Point}

theorem w134080 (hF : w513139) (hL₁ : w266749 W₁ L₁)
    (hL₂ : w266749 W₂ L₂) (he₁ : w831277 W₁ p e₁)
    (he₂ : w831277 W₂ p e₂) {ω : ℂ} (w049410 : ω ∈ w036980 L₁ L₁)
    {w218460 : W₁.toAffine.Point →+ W₁.toAffine.Point}
    (w939993 : ∀ z, w218460 (w778996 W₁ L₁ z) = w778996 W₁ L₁ (ω * z))
    (hN : ∀ c : ZMod p, w496457 e₁ e₁ w218460 ≠ c • 1) {β₁ : ℂ} (hβ₁ : β₁ ∈ w036980 L₁ L₂)
    {Ψ₁ : W₁.toAffine.Point →+ W₂.toAffine.Point}
    (w857824 : ∀ z, Ψ₁ (w778996 W₁ L₁ z) = w778996 W₂ L₂ (β₁ * z))
    (hX : ∀ a b : ZMod p, w496457 e₁ e₂ Ψ₁ ≠ a • 1 + b • w496457 e₁ e₁ w218460)
    (τ : ℂ ≃+* ℂ) (hτ₁ : W₁.map (τ : ℂ →+* ℂ) = W₁) (hτ₂ : W₂.map (τ : ℂ →+* ℂ) = W₂)
    (hcong : ∀ a b, w565881 (τ : ℂ →+* ℂ) hτ₁ (e₁ a) = e₁ b →
      w565881 (τ : ℂ →+* ℂ) hτ₂ (e₂ a) = e₂ b) (w943983 : τ ω = ω) (w131149 : τ β₁ = β₁) :
    ∃ c : ZMod p, ∀ v, w565881 (τ : ℂ →+* ℂ) hτ₁ (e₁ v) = e₁ (c • v) := by
  have w869762 : ∀ z, w218460 (w778996 W₁ L₁ z) = w778996 W₁ L₁ (τ ω * z) := by
    simpa only [w943983] using w939993
  have w290968 : ∀ z, Ψ₁ (w778996 W₁ L₁ z) = w778996 W₂ L₂ (τ β₁ * z) := by
    simpa only [w131149] using w857824
  have w266954 := w439317 hF τ hτ₁ hτ₁ hL₁ hL₁ he₁ he₁ (fun _ _ h => h) w049410 w939993 w869762
  have w365658 := w439317 hF τ hτ₁ hτ₂ hL₁ hL₂ he₁ he₂ hcong hβ₁ w857824 w290968
  obtain ⟨c, hc⟩ := w480516 hN w266954.symm w365658.symm hX
  refine ⟨c, fun v => ?_⟩
  rw [← w374017 he₁, hc, Matrix.smul_mulVec, Matrix.one_mulVec]

end w387988
