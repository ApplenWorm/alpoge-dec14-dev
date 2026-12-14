module
public import P.M64649

@[expose] public section

namespace w387988

theorem w812011 (hF : w513139) {W₁ W₂ : WeierstrassCurve ℂ}
    {L₁ L₂ : PeriodPair} (hL₁ : w266749 W₁ L₁) (hL₂ : w266749 W₂ L₂) {a : ℂ}
    (ha : ∀ ω ∈ L₁.lattice, a * ω ∈ L₂.lattice) :
    ∃ Ψ : W₁.toAffine.Point →+ W₂.toAffine.Point,
      ∀ z, Ψ (w778996 W₁ L₁ z) = w778996 W₂ L₂ (a * z) := by
  classical
  have hs := w803032 hF hL₁
  have key : ∀ z w, w778996 W₁ L₁ z = w778996 W₁ L₁ w →
      w778996 W₂ L₂ (a * z) = w778996 W₂ L₂ (a * w) := by
    intro z w h
    have hzw : z - w ∈ L₁.lattice := by
      rw [← w827381 hF hL₁]
      have e := w078145 hF hL₁ (z - w) w
      rw [sub_add_cancel, h] at e
      exact add_right_cancel (e.symm.trans (zero_add _).symm)
    have h0 := (w827381 hF hL₂ (a * (z - w))).2 (ha _ hzw)
    have e := w078145 hF hL₂ (a * (z - w)) (a * w)
    rwa [← mul_add, sub_add_cancel, h0, zero_add] at e
  have hΨ : ∀ z, w778996 W₂ L₂ (a * Function.surjInv hs (w778996 W₁ L₁ z)) =
      w778996 W₂ L₂ (a * z) := fun z ↦ key _ _ (Function.surjInv_eq hs _)
  refine ⟨{ toFun := fun P ↦ w778996 W₂ L₂ (a * Function.surjInv hs P),
            map_zero' := ?_, map_add' := ?_ }, hΨ⟩
  · have e := hΨ 0
    rwa [(w827381 hF hL₁ 0).2 (zero_mem _), mul_zero,
      (w827381 hF hL₂ 0).2 (zero_mem _)] at e
  · intro P Q
    obtain ⟨z, rfl⟩ := hs P
    obtain ⟨w, rfl⟩ := hs Q
    rw [← w078145 hF hL₁, hΨ, hΨ, hΨ, mul_add, w078145 hF hL₂]

end w387988
