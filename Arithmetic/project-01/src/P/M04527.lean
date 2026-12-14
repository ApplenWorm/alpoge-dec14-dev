module
public import P.M13684

@[expose] public section

noncomputable section

namespace w439130.w611278

open NumberField IsDedekindDomain

theorem w058612 (h₂ : w277865) (h₃ : w056412)
    (h₄ : w642871) (h₅ : w917187) (h₆ : w991173) (h₇ : w885533)
    (h₈ : ∀ g, @w991204 g) (h₉ : ∀ g, @w109744 g) : w667731 := by
  have hnz := h₃ h₂
  have hlc := h₇ (h₄ hnz) (h₆ hnz h₅)
  intro g
  obtain ⟨M₁, hM₁, hA⟩ := hlc g
  refine ⟨M₁, hM₁, fun M hM hdvd τ hτ L _ _ i y hy F _ _ ρ hρ m hm => ?_⟩
  exact h₉ g L _ m (h₈ g L _ m (hA M hM hdvd τ hτ L i y hy F ρ hρ m hm))

theorem w206682 (hA : w667731) (h₁₀ : w149253)
    (h₁₁ : ∀ g, @w286548 g) : w882261 := by
  intro g
  obtain ⟨M₁, hM₁, hA⟩ := hA g
  obtain ⟨M₂, hM₂, hB⟩ := h₁₀ g
  refine ⟨M₁ * M₂, by positivity, fun M hM hdvd τ hτ L _ _ i y hy hζ hD F _ _ ρ hρ m hm => ?_⟩
  have d₁ : M₁ ∣ M := Dvd.dvd.trans ⟨M₂, rfl⟩ hdvd
  have d₂ : M₂ ∣ M := Dvd.dvd.trans ⟨M₁, by ring⟩ hdvd
  have hc := hA M hM d₁ τ hτ L i y hy F ρ hρ m hm
  exact ⟨hc, h₁₁ g L _ m hc (hB M hM d₂ τ hτ L i y hy hζ hD F ρ hρ m hm)⟩

end w439130.w611278
