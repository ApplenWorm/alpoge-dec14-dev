import P.M77761
import P.M86607
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [w399838.w814828.w028937]
set_option autoImplicit false
noncomputable section
namespace w581521.w476069.v011509
open Matrix w581521.L
open w692049 (w555103)
variable {n l : ℕ} {H : w555103 n l} {R : Type} [CommRing R] {Λ : v574918 l} {A : Subring R} {Ψ w306442 : Set (Fin l → ℤ)}
variable {i j : Fin n} {m : ℤ} {ν μ : Fin l → ℤ} {g g' : w427199 n R}
theorem w656754 (σ : Std H) : w399838.Y.w213904 ((w399838.Y.w943200 n).v873474 ((w399838.Y.w943200 l).v873474 (w399838.Y.w943200 H))) (w399838.Y.v836415 1) w399838.Y.w943200 fun (c₀ : ℕ) => ∀ c : ℕ, c₀ ≤ c → ∀ (R : Type) [CommRing R], IsUnit (c.factorial : R) → w112899 H R :=
  w399838.w814828.v132842 1 (w321958 σ) fun _ => w399838.w814828.w777398 (w321958 σ) (w399838.w476069.w737895 σ)
variable {u : Fin l → Rˣ}
end w581521.w476069.v011509
