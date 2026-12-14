import P.M29925
import P.M64258
import P.M29224
import P.M63490
import P.M60355
import P.M84208
import P.M99271

namespace w439130.v875870
open w439130.V w439130.V.w618655 w439130.V.w214750 w439130.V.w052580

theorem w519636 : w997902 where
  wedge := w514467
  evaluation := w052696
  basis := w060455
  w151690 := w934060
  dual := w850248.w207820
  w810432 := v518328.w919655
  transfer := v518328.w472349
  sections := V.v992012.w451509.w029522
  w617252 := w109543

theorem w058756 (s : w175802) : w451509 :=
  w034730 w519636 s v262029.w374723.w410618.w701540 v262029.w374723.w410618.w394067

theorem w941856 (g : ℕ) : w958404 g ≤ ack 16 (g + 5) := by
  have step : ∀ x, x + 5 ≤ ack 13 x := fun x => by
    have := add_add_one_le_ack 13 x
    omega
  have w803773 : ∀ f : ℕ → ℕ, Monotone f → (∀ x, x + 5 ≤ f x) → ∀ b, f (b + 5) ≤ f^[5] b := fun f hf hs b => by
    have h₁ := hs b
    have h₂ := hs (f b)
    have h₃ := hs (f (f b))
    have h₄ := hs (f (f (f b)))
    exact hf (show b + 5 ≤ f (f (f (f b))) by omega)
  have all : ∀ i b, w126701^[i] w214750.w958404 b ≤ (ack (13 + i))^[5] b := fun i => by
    induction i with
    | zero => exact w803773 _ (ack_mono_right 13) step
    | succ i ih =>
      rw [Function.iterate_succ_apply', ← Nat.add_assoc]
      exact w258389 (by omega) ih
  rw [Nat.add_comm g]
  exact (all 2 g).trans (w120644 15 5 g)

end w439130.v875870
