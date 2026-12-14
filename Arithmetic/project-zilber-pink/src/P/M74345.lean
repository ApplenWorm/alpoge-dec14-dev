import P.M30037
import P.M89270
import P.M33187
import P.M34262
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option synthInstance.maxHeartbeats 80000
set_option linter.all false
variable [w399838.w930260.Sc]
set_option autoImplicit false
noncomputable section
namespace w581521.w926680.w038461
open Matrix Polynomial Finset
section
variable {R : Type} [CommRing R] (n : ℕ)
end
theorem w569025 : w276104 := fun m => by
  obtain ⟨c, l, r, l', h⟩ := w399838.W.w946412 m
  have := w399838.w930260.w588642.w309973 l
  have := w399838.w930260.w588642.w309973 l'
  exact ⟨c, r, h⟩
end w581521.w926680.w038461
