import P.M99302
import P.M86607
import P.M22567
import P.M31773
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [w399838.w814828.w028937]
set_option autoImplicit false
noncomputable section
namespace w581521.w476069
open Matrix w581521.L
open w692049 (w555103)
variable {n l : ℕ} {H : w555103 n l} {R : Type} [CommRing R]
open v011509 (v174850 w189449 w112899 w682062)
open IsLocalRing PowerSeries
variable {Λ : v574918 l}
theorem w595630 (reg : w604362) (σ : Std H) : w399838.Y.w213904 ((w399838.Y.w943200 n).v873474 ((w399838.Y.w943200 l).v873474 (w399838.Y.w943200 H))) (w399838.Y.v836415 2) w399838.Y.w943200 fun c => 0 < c ∧ ∀ c', c ≤ c' → ∀ (k : Type) [Field k], IsUnit (c'.factorial : k) →
    w753623 H k ∧ w112899 H k ∧ ∀ Λ, w503306 H k Λ :=
  by
  obtain ⟨c, a, b⟩ := σ.w226299
  obtain ⟨d, _, e⟩ := reg n l H σ
  exact ⟨c + d, by omega, fun c' f k _ u => ⟨(b c' (by omega) k u).1, (b c' (by omega) k u).2, fun Λ =>
    e Λ k⟦X⟧ _ (v011509.w035940 (v011509.w414567 (by omega) (map_natCast (C : k →+* k⟦X⟧) c'.factorial ▸ u.map (C : k →+* k⟦X⟧))))⟩⟩
variable {k : Type} [Field k] (γ : w753623 H k) (δ : w112899 H k)
include γ δ
variable [IsAlgClosed k] (w510753 : w503306 H k Λ)
include w510753
omit γ δ w510753
end w581521.w476069
