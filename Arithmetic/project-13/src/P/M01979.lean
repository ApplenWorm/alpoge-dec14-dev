import P.M66801
import P.M29007

namespace w439130.w078010
open w351061 NumberField

def w968224 : Prop := ∀ r n : ℕ,
  v274497.w412950 r n (2 ^ 2 ^ ((r + 3).factorial ^ 160 * (n + 2) ^ 2)) (2 ^ ((r + 3).factorial ^ 160 * (n + 2) ^ 2))

def w754962 : Prop := ∀ d n : ℕ, w725609 d (1 / (n + 1)) (2 ^ 2 ^ ((d + 3).factorial ^ 160 * (n + 2) ^ 2) : ℕ)

theorem w981245 (h : w968224) : w754962 := fun d n F _ _ hF x h₀ h₁ => by
  have := h d n ℚ F hF x h₀ h₁
  rw [hF] at this
  simpa [discr_rat] using this

end w439130.w078010
