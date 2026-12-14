import P.M23170
import P.M86607
import P.M50284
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
variable {i j : Fin n} {m : ℤ} {ν : Fin l → ℤ} {Λ : v574918 l} {A : Subring R} {Ψ w306442 S : Set (Fin l → ℤ)} {g t : w427199 n R}
theorem Std.w863239 (σ : Std H) : w399838.Y.w213904 ((w399838.Y.w943200 n).v873474 ((w399838.Y.w943200 l).v873474 (w399838.Y.w943200 H))) (w399838.Y.v836415 1) w399838.Y.w943200 fun c => 0 < c ∧ (∀ {i j m ν}, w129986 H i j m ν → m.natAbs ≤ c) ∧
    ∀ c', c ≤ c' → ∀ (R : Type) [CommRing R], IsUnit (c'.factorial : R) → w753623 H R :=
  w399838.w814828.v132842 1 σ.w507285 fun _ => w399838.w814828.w777398 σ.w507285 (w399838.w476069.w815227 σ)
theorem w931625 : w537828 :=
  w399838.w814828.w305675 w175995 (w399838.w476069.v940478 w399838.w814828.w722080).rel
end w581521.w476069
