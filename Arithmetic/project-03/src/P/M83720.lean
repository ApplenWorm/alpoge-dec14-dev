import P.M77920
import P.M20675

namespace w595962

open w807688

def w296817 (g d t : ℕ) : Prop := ∀ (K : w870640) [NumberField K] (A : w589644 K), Module.finrank ℚ K ≤ d →
  dim A ≤ g → {P : w300491 A (RingHom.id K) | IsOfFinAddOrder P}.encard ≤ t ∧
    {P : w207321 A | IsOfFinAddOrder P ∧ ∀ s : v419327 K, s • P = P}.encard ≤ t

def w162665 : Prop := (w313156.v878938 → ∀ g d, ∃ t, w296817 g d t) ∧
  (w313156.w547078 → ∃ t : ℕ → ℕ → ℕ, Computable₂ t ∧ ∀ g d, w296817 g d (t g d))

end w595962
