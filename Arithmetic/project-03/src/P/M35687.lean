module
public import P.M37356

@[expose] public section

namespace w439130.w611278

theorem w354455 (P : Cone → ℕ → ℕ → ℕ → Prop)
    (hcone : ∀ g : ℕ, 2 ≤ g → ∃ M₀ : ℕ, 0 < M₀ ∧ ∀ M : ℕ, 0 < M → M₀ ∣ M →
      ∃ (𝒞 : Cone) (b : ℕ), 𝒞.v907411 g M ∧ P 𝒞 g (g * w277345 g - 2) b)
    (w114966 : ∀ (𝒞 : Cone) (g e b : ℕ), 0 < g → P 𝒞 g e b → 𝒞.v768034 g e b) : w491654 := by
  intro g hg
  obtain ⟨M₀, w140021, h⟩ := hcone g hg
  refine ⟨M₀, w140021, fun M hM hdvd => ?_⟩
  obtain ⟨𝒞, b, hθ, hP⟩ := h M hM hdvd
  exact ⟨𝒞, b, hθ, w114966 𝒞 g _ b (by omega) hP⟩

end w439130.w611278
