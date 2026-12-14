import P.M50740
import P.M64258
import P.M35572
import P.M29224
import P.M93424

namespace w439130.w027122
open w439130.V.w618655 w439130.V.w214750 w439130.v262029.w374723.w410618 w439130.w056610

theorem v925712 : v689195 := w246461 v518328.w919655 v518328.w472349 V.v992012.w451509.w029522
  w109543 w701540

theorem w771921 : w564828 := w388078 v518328.w919655 v518328.w472349 V.v992012.w451509.w029522
  w109543 w394067

theorem w649625 : w274153 := w150405 v861911.v940478 v861911.w024884 w832602.v556251.w962301

theorem w043856 (g : ℕ) : w685127 g ≤ ack 15 (g + 5) := by
  have step : ∀ x, x + 5 ≤ ack 13 x := fun x => by
    have := add_add_one_le_ack 13 x
    omega
  have mono := ack_mono_right 13
  have w803773 : ∀ f : ℕ → ℕ, Monotone f → (∀ x, x + 5 ≤ f x) → ∀ b, f (b + 5) ≤ f^[5] b := fun f hf hs b => by
    have h₁ := hs b
    have h₂ := hs (f b)
    have h₃ := hs (f (f b))
    have h₄ := hs (f (f (f b)))
    exact hf (show b + 5 ≤ f (f (f (f b))) by omega)
  rw [Nat.add_comm]
  exact (w258389 (G := w958404) (m := 13) (by norm_num) (w803773 _ mono step) g).trans (w120644 14 5 g)

end w439130.w027122
