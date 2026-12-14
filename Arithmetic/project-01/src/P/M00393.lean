module
public import P.M53833

@[expose] public section

noncomputable section
namespace w439130.w611278.w561494.w596350
open Dual

def w277483 : Prop := ∀ (s : w267866) (L : Subfield w687479) (π : w687479) (C : Finset w687479), w302273 s s.v L π →
  ∃ (L' : Subfield w687479) (π' : w687479), L ≤ L' ∧ (C : Set w687479) ⊆ L' ∧ w302273 s s.v L' π'

def w914115 : Prop := w135282 → w340221 → ∀ (F : Type) [Field F] [Algebra w687479 F] (K : Subfield F) (g : ℕ)
  (φ : F) (x f : Fin g → F), φ ∈ K → (∀ i, x i ∈ K) → (∀ i, f i ∈ K) → v359387 w687479 f →
    ∃ ψ ∈ K, v489398 w687479 φ x = v489398 w687479 ψ f

end w439130.w611278.w561494.w596350
