import P.M04843
import P.M86607
import P.M78803
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [w399838.w814828.w028937]
set_option autoImplicit false
noncomputable section
namespace w581521.w380013.w559729
open Matrix
open w692049 (w555103)
variable {n l p m : ℕ} {H : w555103 n l} {μ : Fin l → ℤ} {Λ : w476069.v574918 l} {A B R : Type} [CommRing A] [CommRing B] [CommRing R]
  {a : w151962 n m R} {x x' : R →+* A} {Y G G' : w427199 n A} {φ : A →+* A} {ψ : B →+* B}
theorem w673617 {w534445 w540083 : ℕ} {w531310 w318115 : w399838.Y.w632472} {Q Q' : ∀ (_ : ℕ) {n l : ℕ}, w555103 n l → (Fin l → ℤ) → w476069.v574918 l → Prop} (h : w453426 (w185926 := w534445) (Sₜ := w531310) fun p _ _ H μ Λ _ => Q p H μ Λ)
    (h' : w453426 (w185926 := w540083) (Sₜ := w318115) fun p _ _ H μ Λ _ => Q p H μ Λ → Q' p H μ Λ) : w453426 (w185926 := (Nat.mul 30 (Nat.add (Nat.add (w399838.Y.v836415 1) w534445) w540083))) (Sₜ := (w531310).v873474 (w318115)) fun p _ _ H μ Λ _ => Q' p H μ Λ := fun n l H s =>
  let (.intro (b := _) c ⟨c0, a⟩) := h n l H s
  let (.intro (b := _) c' ⟨_, b⟩) := h' n l H s
  ⟨c + c', by omega, fun Λ p μ hp e w => b Λ p μ hp (by omega) w (a Λ p μ hp (by omega) w)⟩
end w581521.w380013.w559729
