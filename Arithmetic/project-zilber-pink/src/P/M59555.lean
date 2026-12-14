module
public import P.M98485

@[expose] public section

noncomputable section
namespace w439130.w966260.w738162
open w439130.w966260.Core NumberField

def w864755 : Prop := ∀ (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (w : w682678 L) (q : ℕ) (y : L),
  Over w q → (∀ h, w827422 w h → h y = y) → ∃ n : ℤ, w628036 w q y = n

end w439130.w966260.w738162
