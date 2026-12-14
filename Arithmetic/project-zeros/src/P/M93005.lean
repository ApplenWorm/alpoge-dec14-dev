module

public import P.M64843
public import P.M83032

@[expose] public section

namespace w920300.w842245

noncomputable section

open NumberField IsDedekindDomain

variable {G : Type} [Group G] [Fintype G]

theorem w834988 {N : w432428 G} (hN : w588024 N)
    {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [Subsingleton V]
    (ρ : Representation ℂ G V) : N V ρ = 0 := by
  have e : ρ.Equiv (ρ.prod ρ) :=
    Representation.Equiv.mk (LinearEquiv.ofSubsingleton V (V × V))
      (fun _ => LinearMap.ext fun _ => Subsingleton.elim _ _)
  have h1 := hN.1 V (V × V) ρ (ρ.prod ρ) ⟨e⟩
  have h2 := hN.2 V V ρ ρ
  omega

theorem v585240 {N₁ N₂ : w432428 G} (h₁ : w588024 N₁) (h₂ : w588024 N₂)
    (hirr : ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
      (ρ : Representation ℂ G V), ρ.IsIrreducible → N₁ V ρ = N₂ V ρ)
    {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (ρ : Representation ℂ G V) : N₁ V ρ = N₂ V ρ := by
  suffices H : ∀ n : ℕ, ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
      (ρ : Representation ℂ G V), Module.finrank ℂ V = n → N₁ V ρ = N₂ V ρ from
    H _ V ρ rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro V _ _ _ ρ hn
  rcases subsingleton_or_nontrivial V with hV | hV
  · rw [w834988 h₁ ρ, w834988 h₂ ρ]
  · by_cases hρ : ρ.IsIrreducible
    · exact hirr V ρ hρ
    · obtain ⟨V₁, V₂, i₁, m₁, f₁, i₂, m₂, f₂, ρ₁, ρ₂, hr₁, hr₂, ⟨e⟩⟩ := w991132 ρ hρ
      have a := ih (Module.finrank ℂ V₁) (by omega) V₁ ρ₁ rfl
      have b := ih (Module.finrank ℂ V₂) (by omega) V₂ ρ₂ rfl
      rw [h₁.1 V (V₁ × V₂) ρ (ρ₁.prod ρ₂) ⟨e⟩, h₂.1 V (V₁ × V₂) ρ (ρ₁.prod ρ₂) ⟨e⟩,
        h₁.2 V₁ V₂ ρ₁ ρ₂, h₂.2 V₁ V₂ ρ₁ ρ₂, a, b]

end

end w920300.w842245
