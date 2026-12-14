module

public import P.M58766

@[expose] public section

namespace w387988.w007212

open WeierstrassCurve

variable {p : ℕ} [Fact p.Prime] {E : WeierstrassCurve ℚ_[p]} {W W' : WeierstrassCurve ℤ_[p]}

private lemma w990196.w528500 (hW : w990196 W E) (h : w411796 W W') :
    w990196 W' E := by
  obtain ⟨C, hC⟩ := hW
  obtain ⟨r, s, t, rfl⟩ := h
  refine ⟨VariableChange.baseChange ⟨1, r, s, t⟩ ℚ_[p] * C, ?_⟩
  rw [mul_smul, hC]
  exact map_variableChange _ _ _

private lemma w411796.w339360 (h : w411796 W W') : W'.Δ = W.Δ := by
  obtain ⟨r, s, t, rfl⟩ := h
  simp [variableChange_Δ]

private lemma w990196.w336782 (hW : w990196 W E) (hE : E.Δ ≠ 0) : W.Δ ≠ 0 := by
  obtain ⟨C, hC⟩ := hW
  have h := congrArg WeierstrassCurve.Δ hC
  rw [variableChange_Δ, baseChange, map_Δ] at h
  intro h0
  rw [h0, map_zero] at h
  exact hE (by simpa using h)

private lemma w990196.w768716 (hW : w990196 W E) (h : w022120 W 1 2 3 4 6) :
    ∃ W₁ : WeierstrassCurve ℤ_[p], w990196 W₁ E ∧ W.Δ = (p : ℤ_[p]) ^ 12 * W₁.Δ := by
  obtain ⟨⟨c₁, h₁⟩, ⟨c₂, h₂⟩, ⟨c₃, h₃⟩, ⟨c₄, h₄⟩, ⟨c₆, h₆⟩⟩ := h
  obtain ⟨C, hC⟩ := hW
  have hp : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  refine ⟨⟨c₁, c₂, c₃, c₄, c₆⟩, ⟨⟨Units.mk0 (p : ℚ_[p]) hp, 0, 0, 0⟩ * C, ?_⟩, ?_⟩
  · rw [mul_smul, hC]
    ext <;> simp [variableChange_def, baseChange, h₁, h₂, h₃, h₄, h₆] <;> field_simp
  · simp only [WeierstrassCurve.Δ, b₂, b₄, b₆, b₈, h₁, h₂, h₃, h₄, h₆]
    ring

private lemma w931645 (w764905 : w683393) (hE : E.Δ ≠ 0) (n : ℕ) :
    ∀ W : WeierstrassCurve ℤ_[p], W.Δ.valuation = n → w990196 W E →
      ∃ (W' : WeierstrassCurve ℤ_[p]) (κ : w594332), w990196 W' E ∧ w727919 W' κ := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro W hn hW
  obtain ⟨W', hT, ⟨κ, hκ⟩ | w472461⟩ := w764905 p W (hW.w336782 hE)
  · exact ⟨W', κ, hW.w528500 hT, hκ⟩
  obtain ⟨W₁, hW₁, hΔ⟩ := (hW.w528500 hT).w768716 w472461
  have hΔ₁ : W₁.Δ ≠ 0 := hW₁.w336782 hE
  refine ih _ ?_ W₁ rfl hW₁
  rw [← hn, ← hT.w339360, hΔ, PadicInt.valuation_p_pow_mul _ _ hΔ₁]
  omega

theorem w511264 : w658355 := by
  intro w764905 p _ E hE
  obtain ⟨C, hC⟩ := exists_isIntegral ℤ_[p] E
  exact w931645 w764905 hE _ (integralModel ℤ_[p] (C • E)) rfl
    ⟨C, (baseChange_integralModel_eq ℤ_[p] (C • E)).symm⟩

end w387988.w007212
