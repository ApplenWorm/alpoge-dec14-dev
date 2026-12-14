module
public import P.M98977
public import P.M69482

@[expose] public section

namespace w387988

open WeierstrassCurve WeierstrassCurve.Affine

variable {W₁ W₂ : WeierstrassCurve ℂ} {L₁ L₂ : PeriodPair} {p : ℕ} [Fact p.Prime]
  {e₁ : (Fin 2 → ZMod p) →+ W₁.toAffine.Point} {e₂ : (Fin 2 → ZMod p) →+ W₂.toAffine.Point}

theorem w440993 (hF : w513139) (hL₁ : w266749 W₁ L₁)
    (hL₂ : w266749 W₂ L₂) (he₁ : w831277 W₁ p e₁) {β : ℂ}
    {Ψ : W₁.toAffine.Point →+ W₂.toAffine.Point}
    (hΨ : ∀ z, Ψ (w778996 W₁ L₁ z) = w778996 W₂ L₂ (β * z)) :
    (∀ a, Ψ (e₁ a) = 0) ↔ β / p ∈ w036980 L₁ L₂ := by
  have hp0 : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
  have w239453 : ∀ z, p • w778996 W₁ L₁ z = w778996 W₁ L₁ (p * z) := fun z ↦ by
    rw [← nsmul_eq_mul]
    exact (map_nsmul (w691310 hF hL₁) p z).symm
  constructor
  · intro h
    change ∀ ω ∈ L₁.lattice, β / p * ω ∈ L₂.lattice
    intro ω hω
    have hT : p • w778996 W₁ L₁ (ω / p) = 0 := by
      rw [w239453, mul_div_cancel₀ _ hp0]
      exact (w827381 hF hL₁ _).2 hω
    obtain ⟨a, ha⟩ := AddMonoidHom.mem_range.1 (he₁.2 _ hT)
    have h0 := h a
    rw [ha, hΨ, w827381 hF hL₂] at h0
    rwa [div_mul_eq_mul_div, mul_div_assoc]
  · intro hm a
    have hm' : ∀ ω ∈ L₁.lattice, β / p * ω ∈ L₂.lattice := hm
    have hT : p • e₁ a = 0 := by
      rw [← map_nsmul]
      convert map_zero e₁
      funext i
      simp [nsmul_eq_mul]
    obtain ⟨z, hz⟩ := w803032 hF hL₁ (e₁ a)
    rw [← hz, w239453, w827381 hF hL₁] at hT
    rw [← hz, hΨ, w827381 hF hL₂]
    have h1 := hm' _ hT
    rwa [← mul_assoc, div_mul_cancel₀ β hp0] at h1

theorem w439317 (hF : w513139) (τ : ℂ ≃+* ℂ)
    (hτ₁ : W₁.map (τ : ℂ →+* ℂ) = W₁) (hτ₂ : W₂.map (τ : ℂ →+* ℂ) = W₂)
    (hL₁ : w266749 W₁ L₁) (hL₂ : w266749 W₂ L₂)
    (he₁ : w831277 W₁ p e₁) (he₂ : w831277 W₂ p e₂)
    (hcong : ∀ a b, w565881 (τ : ℂ →+* ℂ) hτ₁ (e₁ a) = e₁ b →
      w565881 (τ : ℂ →+* ℂ) hτ₂ (e₂ a) = e₂ b) {β : ℂ} (hβ : β ∈ w036980 L₁ L₂)
    {Ψ w306442 : W₁.toAffine.Point →+ W₂.toAffine.Point}
    (hΨ : ∀ z, Ψ (w778996 W₁ L₁ z) = w778996 W₂ L₂ (β * z))
    (w795795 : ∀ z, w306442 (w778996 W₁ L₁ z) = w778996 W₂ L₂ (τ β * z)) :
    w496457 e₁ e₂ w306442 * w496457 e₁ e₁ (w565881 (τ : ℂ →+* ℂ) hτ₁) =
      w496457 e₁ e₁ (w565881 (τ : ℂ →+* ℂ) hτ₁) * w496457 e₁ e₂ Ψ := by
  have hβ' : ∀ ω ∈ L₁.lattice, β * ω ∈ L₂.lattice := hβ
  have hR : w496457 e₂ e₂ (w565881 (τ : ℂ →+* ℂ) hτ₂) =
      w496457 e₁ e₁ (w565881 (τ : ℂ →+* ℂ) hτ₁) := by
    ext i j
    have h₁ := (w374017 (e₁ := e₁) he₁
      (w565881 (τ : ℂ →+* ℂ) hτ₁) (Pi.single j 1)).symm
    have h₂ := w374017 (e₁ := e₂) he₂ (w565881 (τ : ℂ →+* ℂ) hτ₂) (Pi.single j 1)
    rw [hcong _ _ h₁] at h₂
    simpa [Matrix.mulVec_single] using congrFun (he₂.1 h₂) i
  have hcomp : (w565881 (τ : ℂ →+* ℂ) hτ₂).comp Ψ = w306442.comp (w565881 (τ : ℂ →+* ℂ) hτ₁) :=
    AddMonoidHom.ext (w804088 hF τ hτ₁ hτ₂ hL₁ hL₂ hβ' hΨ w795795)
  rw [← w363627 he₁ he₂, ← hcomp, w363627 he₂ he₂, hR]

end w387988
