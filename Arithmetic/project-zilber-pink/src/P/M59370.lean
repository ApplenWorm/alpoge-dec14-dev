import P.M71452
import P.M86607
import P.M22567
import P.M79009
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
open IsLocalRing
variable {i j : Fin n} {m : ℤ} {ν : Fin l → ℤ} {Λ : v574918 l}
variable {p : ℕ} {W : Type} [CommRing W] [IsLocalRing W] {σ : W →+* W}
theorem w941060 (w644784 : w380013.w460388) : w556393.w015778 := fun s => by
  obtain ⟨c, -, hc⟩ := s.hH.1.w226299
  refine ⟨c + 17, by omega, ?_⟩
  rintro p e rfl hp k S
  obtain ⟨γ, δ⟩ := hc c le_rfl _ ((w433164 w644784 e).v236714 (by omega))
  exact w114593 (w433164 w644784 e) (by omega) γ δ
end w581521.w476069
