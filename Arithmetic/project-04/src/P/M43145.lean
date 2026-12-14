module
public import P.M48646

@[expose] public section

namespace w387988.w875162.w044109

open scoped Classical

namespace w647418

variable {W : WeierstrassCurve v864631} {σ : v864631 ≃ₐ[ℚ] v864631}

theorem w084608 (hW : W.map (σ : v864631 →+* v864631) = W) (x y : v864631) :
    W.toAffine.negY (σ x) (σ y) = σ (W.toAffine.negY x y) := by
  have h := WeierstrassCurve.Affine.map_negY (W' := W.toAffine) (σ : v864631 →+* v864631) x y
  rw [show W.toAffine.map (σ : v864631 →+* v864631) = W.toAffine from hW] at h
  exact h

theorem w447394 (hW : W.map (σ : v864631 →+* v864631) = W) (x₁ x₂ y₁ y₂ : v864631) :
    W.toAffine.slope (σ x₁) (σ x₂) (σ y₁) (σ y₂) = σ (W.toAffine.slope x₁ x₂ y₁ y₂) := by
  have h := WeierstrassCurve.Affine.map_slope (W := W.toAffine) (σ : v864631 →+* v864631) x₁ x₂ y₁ y₂
  rw [show W.toAffine.map (σ : v864631 →+* v864631) = W.toAffine from hW] at h
  exact h

theorem w844531 (hW : W.map (σ : v864631 →+* v864631) = W) (x₁ x₂ ℓ : v864631) :
    W.toAffine.addX (σ x₁) (σ x₂) (σ ℓ) = σ (W.toAffine.addX x₁ x₂ ℓ) := by
  have h := WeierstrassCurve.Affine.map_addX (W' := W.toAffine) (σ : v864631 →+* v864631) x₁ x₂ ℓ
  rw [show W.toAffine.map (σ : v864631 →+* v864631) = W.toAffine from hW] at h
  exact h

theorem w343745 (hW : W.map (σ : v864631 →+* v864631) = W) (x₁ x₂ y₁ ℓ : v864631) :
    W.toAffine.addY (σ x₁) (σ x₂) (σ y₁) (σ ℓ) = σ (W.toAffine.addY x₁ x₂ y₁ ℓ) := by
  have h := WeierstrassCurve.Affine.map_addY (W' := W.toAffine) (σ : v864631 →+* v864631) x₁ y₁ x₂ ℓ
  rw [show W.toAffine.map (σ : v864631 →+* v864631) = W.toAffine from hW] at h
  exact h

end w647418

open w647418 WeierstrassCurve.Affine in
theorem w540694 : w647418 := by
  intro W σ hW P Q P' Q' hP hQ
  rcases hP with ⟨rfl, rfl⟩ | ⟨x₁, y₁, h₁, h₁', rfl, rfl⟩
  · simpa only [zero_add] using hQ
  rcases hQ with ⟨rfl, rfl⟩ | ⟨x₂, y₂, h₂, h₂', rfl, rfl⟩
  · simp only [add_zero]
    exact Or.inr ⟨x₁, y₁, h₁, h₁', rfl, rfl⟩
  by_cases hxy : x₁ = x₂ ∧ y₁ = W.toAffine.negY x₂ y₂
  · refine Or.inl ⟨Point.add_of_Y_eq hxy.1 hxy.2, Point.add_of_Y_eq (by rw [hxy.1]) ?_⟩
    rw [hxy.2, w084608 hW]
  · have hxy' : ¬(σ x₁ = σ x₂ ∧ σ y₁ = W.toAffine.negY (σ x₂) (σ y₂)) := by
      rintro ⟨hx, hy⟩
      rw [w084608 hW] at hy
      exact hxy ⟨σ.injective hx, σ.injective hy⟩
    have hN : W.toAffine.Nonsingular (σ (W.toAffine.addX x₁ x₂ (W.toAffine.slope x₁ x₂ y₁ y₂)))
        (σ (W.toAffine.addY x₁ x₂ y₁ (W.toAffine.slope x₁ x₂ y₁ y₂))) := by
      rw [← w844531 hW, ← w343745 hW, ← w447394 hW]
      exact nonsingular_add h₁' h₂' hxy'
    refine Or.inr ⟨_, _, _, hN, Point.add_some hxy, ?_⟩
    rw [Point.add_some hxy']
    simp only [Point.some.injEq]
    rw [w447394 hW, w844531 hW, w343745 hW]
    exact ⟨rfl, rfl⟩

end w387988.w875162.w044109
