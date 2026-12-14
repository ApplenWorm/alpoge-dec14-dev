import P.M90041
import P.M49097

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace w439130.w906888.w565755.v249888
open w357961 w357961.w075803 w903466 w439130.w906888
open w357961.w560388 (v645707 w623087 w169362)

def w002795 : Prop := w134372 fun ζ ξ κ => w970193 ζ ξ κ → ∀ l, w958844 ξ l → w230630 ξ l

def w685675 : Prop := w521680 → w134372 fun {p} _ _ _ {n} ζ ξ κ => w970193 ζ ξ κ →
  ∀ κ₁ l, w216828 ζ κ κ₁ l → ∀ {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (Z Z' : A → w131897 → ZMod (p ^ n)) (V : B → w131897 → ZMod (p ^ n)),
    w369767 (fun ω α => Sum.elim Z V α ω) → w369767 (fun ω α => Sum.elim Z' V α ω) →
    (∀ b, ∃ N, w849707 ζ ξ (Sum.elim Z V) (.inr b) N ∧ w849707 ζ ξ (Sum.elim Z' V) (.inr b) N) →
    ∀ (b : B) (k : A) (c : ℕ) (t : w080701.w702044 p) (j : Fin n),
      dist (ξ (Sum.elim Z V) (w846462 b k c t) (Pi.single ((), j) 1))
        (ξ (Sum.elim Z' V) (w846462 b k c t) (Pi.single ((), j) 1)) ≤ 4 * l * √(w080701.H fun ω => Z k ω - Z' k ω)

def w750823 : Prop := w521680 → w859223 → w434613 → w932736 → w965869 → w447415 →
  w685675 → w134372 fun ζ ξ κ => w970193 ζ ξ κ →
  ∀ κ₁ l, w216828 ζ κ κ₁ l → w958844 ξ l

end w439130.w906888.w565755.v249888
