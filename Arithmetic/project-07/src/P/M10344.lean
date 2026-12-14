module
public import P.M91382
public import P.M05836
public import P.M28826

@[expose] public section

namespace w387988

open WeierstrassCurve WeierstrassCurve.Affine

variable {W₁ W₂ : WeierstrassCurve ℂ} {L₁ L₂ : PeriodPair} {p : ℕ} [Fact p.Prime]
  {e₁ : (Fin 2 → ZMod p) →+ W₁.toAffine.Point} {e₂ : (Fin 2 → ZMod p) →+ W₂.toAffine.Point}

theorem w380151 (hF : w513139) (hL₁ : w266749 W₁ L₁)
    (hL₂ : w266749 W₂ L₂) (hp : 3 ≤ p) (he₁ : w831277 W₁ p e₁)
    (he₂ : w831277 W₂ p e₂) {ω : ℂ} (w049410 : ω ∈ w036980 L₁ L₁)
    {w218460 : W₁.toAffine.Point →+ W₁.toAffine.Point}
    (w939993 : ∀ z, w218460 (w778996 W₁ L₁ z) = w778996 W₁ L₁ (ω * z))
    (hV : ∀ β ∈ w036980 L₁ L₂, ∀ Ψ : W₁.toAffine.Point →+ W₂.toAffine.Point,
      (∀ z, Ψ (w778996 W₁ L₁ z) = w778996 W₂ L₂ (β * z)) →
        ∃ a b : ZMod p, w496457 e₁ e₂ Ψ = a • 1 + b • w496457 e₁ e₁ w218460)
    (τ : ℂ ≃+* ℂ) (hτ₁ : W₁.map (τ : ℂ →+* ℂ) = W₁) (hτ₂ : W₂.map (τ : ℂ →+* ℂ) = W₂)
    (hcong : ∀ a b, w565881 (τ : ℂ →+* ℂ) hτ₁ (e₁ a) = e₁ b →
      w565881 (τ : ℂ →+* ℂ) hτ₂ (e₂ a) = e₂ b) (w943983 : τ ω = ω) {β₀ : ℂ}
    (hβ₀ : β₀ ∈ w036980 L₁ L₂) (w552367 : β₀ ≠ 0) {u : ℂ} (hu : u ^ 12 = 1)
    (huH : ∀ β ∈ w036980 L₁ L₂, τ β = u * β) : ∀ β ∈ w036980 L₁ L₂, τ β = β := by
  classical
  set R := w496457 e₁ e₁ (w565881 (τ : ℂ →+* ℂ) hτ₁)
  set N := w496457 e₁ e₁ w218460
  have w266954 : Commute R N := by
    have h := w439317 hF τ hτ₁ hτ₁ hL₁ hL₁ he₁ he₁ (fun _ _ h ↦ h) w049410 w939993
      (w306442 := w218460) (by simpa [w943983] using w939993)
    exact h.symm
  have w286941 : IsUnit R := by
    refine Matrix.mulVec_injective_iff_isUnit.1 fun a b hab ↦ he₁.1 ?_
    apply w616696 (τ : ℂ →+* ℂ) hτ₁
    rw [← w374017 he₁, ← w374017 he₁, hab]
  have key : ∀ β ∈ w036980 L₁ L₂, (τ β - β) / p ∈ w036980 L₁ L₂ := by
    intro β hβ
    have hβ' : ∀ ω ∈ L₁.lattice, β * ω ∈ L₂.lattice := hβ
    obtain ⟨Ψ, hΨ⟩ := w812011 hF hL₁ hL₂ hβ'
    obtain ⟨w306442, w795795⟩ := w812011 hF hL₁ hL₂
      (w897825 (τ := τ) hF hτ₁ hτ₂ hL₁ hL₂ hβ')
    have hconj := w439317 hF τ hτ₁ hτ₂ hL₁ hL₂ he₁ he₂ hcong hβ hΨ w795795
    obtain ⟨a, b, hab⟩ := hV β hβ Ψ hΨ
    have hcomm : Commute R (w496457 e₁ e₂ Ψ) := by
      rw [hab]
      exact ((Commute.one_right R).smul_right a).add_right (w266954.smul_right b)
    have hM : w496457 e₁ e₂ w306442 = w496457 e₁ e₂ Ψ :=
      w286941.mul_right_cancel (hconj.trans hcomm.eq)
    have hD : ∀ z, (w306442 - Ψ) (w778996 W₁ L₁ z) = w778996 W₂ L₂ ((τ β - β) * z) := by
      intro z
      rw [AddMonoidHom.sub_apply, hΨ, w795795, sub_mul]
      exact (map_sub (w691310 hF hL₂) _ _).symm
    refine (w440993 hF hL₁ hL₂ he₁ hD).1 fun a ↦ ?_
    rw [AddMonoidHom.sub_apply, ← w374017 he₂, ← w374017 he₂, hM,
      sub_self]
  have hu1 : u = 1 := w552851 hp hu
    (fun β hβ ↦ by simpa [huH β hβ] using key β hβ) hβ₀ w552367
  intro β hβ
  rw [huH β hβ, hu1, one_mul]

end w387988
