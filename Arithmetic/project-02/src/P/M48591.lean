import P.M80078
import P.M45668
import P.M42441
import P.M28132
import P.M54371
import P.M44383
import P.M23819
import P.M91683
import P.M53690
import P.M64258
import P.M60032

namespace w439130.w117275
open w439130.V w439130.V.w618655 w439130.V.w214750 w439130.V.w052580 w439130.w329409 w439130.v262029.w374723.w410618

theorem w519636 : w329409.w997902 where
  pole := w850248.w850077
  dual := w850248.w207820
  ext := w850248.w122785
  w810432 := v518328.w919655
  root := v518328.w575562
  minpoly := v518328.w024286
  factor := v518328.w295778
  w363672 := v518328.w414279 v651840.w925191 v651840.w810044 v651840.w865944
  w617252 := w109543

theorem w197047 (i g : ℕ) : w126701^[i] w958404 g ≤ ack (14 + i) (g + 5) := by
  have step : ∀ x, x + 5 ≤ ack 13 x := fun x => by
    have := add_add_one_le_ack 13 x
    omega
  have w803773 : ∀ f : ℕ → ℕ, Monotone f → (∀ x, x + 5 ≤ f x) → ∀ b, f (b + 5) ≤ f^[5] b := fun f hf hs b => by
    have h₁ := hs b
    have h₂ := hs (f b)
    have h₃ := hs (f (f b))
    have h₄ := hs (f (f (f b)))
    exact hf (show b + 5 ≤ f (f (f (f b))) by omega)
  have all : ∀ b, w126701^[i] w958404 b ≤ (ack (13 + i))^[5] b := by
    induction i with
    | zero => exact w803773 _ (ack_mono_right 13) step
    | succ i ih =>
      rw [Function.iterate_succ_apply', ← Nat.add_assoc]
      exact w258389 (by omega) ih
  rw [Nat.add_comm g, show 14 + i = 13 + i + 1 by omega]
  exact (all g).trans (w120644 _ 5 g)

theorem w006280 (g : ℕ) : w068828 g ≤ ack 17 (g + 5) := w197047 3 g

theorem w425346 (g : ℕ) : w866020 g ≤ ack 18 (g + 5) := by
  have h := w197047 (3 + 1) g
  rw [Function.iterate_succ_apply'] at h
  exact h

open w056610 in
theorem w507086 (s : w836271) : w329409.w451509 ∧ w688181 :=
  have l := v569708 v518328.w919655 v518328.w472349 V.v992012.w451509.w029522 w109543
    w962329 w451230 w297602 w875029 w429650 w838851 w942611
  have h := w034730 w519636 s (l.1 w701540) (l.2 w394067) w701540 w394067
  ⟨h, w946776 w701540 w394067 h⟩

theorem w727088 (h : w329409.w451509) : w351061.w620450 ∧ w351061.w818979 ∧ w351061.w604355 :=
  ⟨w326190 _ h.1.2.2.1, w543451 _ h.2.2.1, w829864 _ h.1.2.2.2⟩

end w439130.w117275
