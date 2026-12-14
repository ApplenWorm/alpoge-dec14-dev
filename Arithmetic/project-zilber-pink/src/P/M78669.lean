import P.M09272
import P.M86607
import P.M58312
import P.M12420
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [w399838.w814828.w028937]
set_option autoImplicit false
noncomputable section
namespace w581521.w438664
open Matrix w581521.w380013 w581521.w380013.w559729 PowerSeries
namespace w719490
variable {n l : ℕ} {H : w692049.w555103 n l} {μ : Fin l → ℤ} {Λ : w476069.v574918 l} {A : Type} [CommRing A] {Z : w295602 n A}
end w719490
theorem w198661 (w644784 : w460388) : w360954 := fun s => by
  obtain ⟨c, c0, g⟩ := w056184 s.hH.1
  refine ⟨c, c0, ?_⟩
  rintro p e rfl l R _
  obtain ⟨w042049, g⟩ := g p e.μ e.v.hp.1 l fun i => by
    have := e.hH.2.2 i
    have := (e.s.w i).2
    rw [abs_le]; omega
  exact w719490.w259627 e.tow681938 e.v.hp.1 w042049 (w644784.2 p e).2.2.1 g
end w581521.w438664
