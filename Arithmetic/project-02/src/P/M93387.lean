import P.M16209

namespace w439130.w902588.v581810

open scoped Classical

theorem w402701 : w147819 := by
  intro hb hc hw he k A B ι _ _ _ Y n w982008 Γ π D e r q T T₀ T₁ T₂ α α₀ α₁ α₂ N τ hg h h₀ h₁ h₂ hT hα hτ
  obtain ⟨s, hs, w000881⟩ := he k A B ι Y n w982008 Γ π D e r q T α N τ hg h hα hτ
  obtain ⟨D', N', b⟩ := h.w173384
  obtain ⟨D₀, N₀, b₀⟩ := h₀.w173384
  obtain ⟨D₁, N₁, b₁⟩ := h₁.w173384
  obtain ⟨D₂, N₂, b₂⟩ := h₂.w173384
  have up : ∀ {U E n'}, Y.w533285 U E n' → E ⊆ D' ∪ D₀ ∪ D₁ ∪ D₂ → n' ≤ N' + N₀ + N₁ + N₂ →
      Y.w533285 U (D' ∪ D₀ ∪ D₁ ∪ D₂) (N' + N₀ + N₁ + N₂) := fun u h1 h2 => ((hb k A B Y).2.2 _ _ _ u).1 _ _ h1 h2
  have c := up b (fun x hx => by simp [hx]) (by omega)
  have c₀ := up b₀ (fun x hx => by simp [hx]) (by omega)
  have c₁ := up b₁ (fun x hx => by simp [hx]) (by omega)
  have c₂ := up b₂ (fun x hx => by simp [hx]) (by omega)
  have e1 := (hc k A B Y s T T _ _ hs c c).1
  have e2 := (hc k A B Y s _ _ _ _ hs (((hb k A B Y).2.2 _ _ _ c₀).2.1 _ c₂)
    (((hb k A B Y).2.2 _ _ _ c).2.1 _ c₁)).1
  have w694113 := hw k A B Y s n _ _ _ _ hs h₀ h₂
  have w033666 := hw k A B Y s n _ _ _ _ hs h h₁
  rw [← hT, e1] at e2
  push_cast at w000881 ⊢
  linear_combination 6 * e2 + w694113 + w033666 - 6 * w000881

end w439130.w902588.v581810
