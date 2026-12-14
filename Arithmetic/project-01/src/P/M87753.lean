import Mathlib

set_option autoImplicit false
open Filter Topology
namespace w675311.w776185.w569026

theorem lift {X₀ X Y₀ Y : Type} [TopologicalSpace X₀] [TopologicalSpace X] [TopologicalSpace Y₀] [TopologicalSpace Y] [T2Space X] [T2Space Y]
    [CompactSpace Y₀] [CompactSpace Y] {a : ℕ} {π₀ : Y₀ → X₀} {π : Y → X} {Ω₀ : Y₀ → ℂ} {Ω : Y → ℂ} {Γ₀ : X₀ → ℂ} {Γ : X → ℂ} (Φ : X₀ ≃ₜ X) {ρ : X₀ → ℂ}
    (c₀ : Continuous π₀) (c : Continuous π) (p₀ : ∀ y, Ω₀ y ^ a = Γ₀ (π₀ y)) (p : ∀ y, Ω y ^ a = Γ (π y))
    (b₀ : ∀ x ζ, ζ ^ a = Γ₀ x → ∃! y, π₀ y = x ∧ Ω₀ y = ζ) (b : ∀ x ζ, ζ ^ a = Γ x → ∃! y, π y = x ∧ Ω y = ζ)
    (r : ∀ x, ρ x ^ a * Γ₀ x = Γ (Φ x)) (w575353 : ∀ x, ρ x ≠ 0)
    (l : ∀ y₀, ∃ δ : X → ℂ, δ (Φ (π₀ y₀)) ≠ 0 ∧ (∀ w, π w = Φ (π₀ y₀) → ContinuousAt (fun w => δ (π w) * Ω w) w) ∧
      ContinuousAt (fun y => δ (Φ (π₀ y)) * (ρ (π₀ y) * Ω₀ y)) y₀) : ∃ Ψ : Y₀ ≃ₜ Y, ∀ y, π (Ψ y) = Φ (π₀ y) := by
  choose Ψ h u using fun y => b (Φ (π₀ y)) (ρ (π₀ y) * Ω₀ y) (by rw [mul_pow, p₀, r])
  have i : Function.Injective Ψ := fun y y' e => by
    have e₁ : π₀ y = π₀ y' := Φ.injective (by rw [← (h y).1, e, (h y').1])
    have e₂ : Ω₀ y = Ω₀ y' := mul_left_cancel₀ (w575353 (π₀ y)) (by rw [← (h y).2, e, (h y').2, e₁])
    exact (b₀ _ _ (p₀ y')).unique ⟨e₁, e₂⟩ ⟨rfl, rfl⟩
  have s : Function.Surjective Ψ := fun w => by
    obtain ⟨x, e⟩ := Φ.surjective (π w)
    obtain ⟨y, ⟨rfl, q⟩, -⟩ := b₀ x (Ω w / ρ x) (by rw [div_pow, p, ← e, ← r, mul_div_cancel_left₀ _ (pow_ne_zero a (w575353 x))])
    exact ⟨y, (u y w ⟨e.symm, by rw [q, mul_div_cancel₀ _ (w575353 _)]⟩).symm⟩
  have k : Continuous Ψ := continuous_iff_ultrafilter.2 fun y g m => by
    obtain ⟨w, -, t⟩ := isCompact_univ.ultrafilter_le_nhds (g.map Ψ) (by simp)
    replace t : Tendsto Ψ g (𝓝 w) := t
    obtain ⟨δ, d0, d1, d2⟩ := l y
    have e₁ : π w = Φ (π₀ y) := tendsto_nhds_unique ((c.tendsto w).comp t)
      ((((Φ.continuous.comp c₀).tendsto y).mono_left m).congr fun z => (h z).1.symm)
    have e₂ : δ (π w) * Ω w = δ (Φ (π₀ y)) * (ρ (π₀ y) * Ω₀ y) := tendsto_nhds_unique ((d1 w e₁).tendsto.comp t)
      ((d2.tendsto.mono_left m).congr fun z => by rw [Function.comp_apply, (h z).1, (h z).2])
    rw [e₁] at e₂
    rwa [← u y w ⟨e₁, mul_left_cancel₀ d0 e₂⟩]
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective Ψ ⟨i, s⟩) k, fun y => (h y).1⟩

end w675311.w776185.w569026
