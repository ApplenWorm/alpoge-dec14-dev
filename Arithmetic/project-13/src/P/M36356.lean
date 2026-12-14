import P.M44987
import Mathlib

section

noncomputable section
namespace w439130.V.w564828.v131027
open Module w351061 Filter

def w581994 {𝒮 : w192698} (X : w156643 𝒮) {κ : Type} (Φ : Finset X.K) (m : X.K → κ → 𝒮.𝔸.L) (i : ℕ)
    (w : Option Nat.Primes) :
    Φ → κ → ℚ := fun f a => by classical exact if X.w806907 i w f then 𝒮.𝔸.val i (m f a) else 0

def v485645 (w : Option Nat.Primes) : AbsoluteValue ℚ ℝ :=
  w.elim Rat.AbsoluteValue.real fun q => haveI : Fact (q : ℕ).Prime :=
      ⟨q.2⟩; Rat.AbsoluteValue.padic q

end w439130.V.w564828.v131027
