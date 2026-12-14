module

public import P.M28268
public import P.M21443

@[expose] public section

noncomputable section
namespace w920300.w296662.w565755
open w920300.w296662 w357961 w357961.w560388

theorem w481549 : w478375 := by
  intro hL p _ _ W _ D S U lam m hU hI ok
  obtain ⟨Ω, X, φ, hφ, hX⟩ := S.w308583 hU hI ok m (Function.Embedding.refl ℕ)
  have hp : p ≠ 2 := by have := S.w868376; omega
  obtain ⟨Λ⟩ := hL p m Ω _ X hp
  exact ⟨{ Ω := Ω, X := X, φ := φ, hφ := hφ, val := hX, Λ := Λ }⟩

end w920300.w296662.w565755
