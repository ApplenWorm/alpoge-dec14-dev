module
public import P.M82107
public import P.M16274
public import P.M58944

@[expose] public section

namespace w387988

theorem w971020 {L₁ L₂ : PeriodPair} {ω : ℂ}
    (hω : ∀ γ ∈ w036980 L₁ L₁, ∃ a b : ℤ, γ = a + b * ω) {β₀ : ℂ}
    (hβ₀ : β₀ ∈ w036980 L₁ L₂) (w552367 : β₀ ≠ 0) :
    ∃ N : ℕ, 0 < N ∧ ∀ β ∈ w036980 L₁ L₂, ∃ a b : ℤ, (N : ℂ) * β = (a + b * ω) * β₀ := by
  obtain ⟨L', hL', -⟩ := w577245 L₂ w552367
  obtain ⟨N, hN, w188591⟩ := w633071 (L := L₁) (L' := L') fun z hz ↦
    (hL' z).mpr (hβ₀ z hz)
  refine ⟨N, hN, fun β hβ ↦ ?_⟩
  obtain ⟨a, b, hab⟩ := hω (N * β / β₀) fun z hz ↦ by
    have hmem : β * z / β₀ ∈ L'.lattice := (hL' _).mpr (by
      rw [mul_div_cancel₀ _ w552367]; exact hβ z hz)
    have := w188591 _ hmem
    rwa [show (N : ℂ) * β / β₀ * z = N * (β * z / β₀) by ring]
  refine ⟨a, b, ?_⟩
  rw [← hab]
  field_simp

end w387988
