import P.M98206
import P.M05632
import P.M58490
import P.M93614
import P.M46760
import Mathlib

set_option linter.unusedSectionVars false
namespace w217432

variable {Ω : Type*} [NormedField Ω] [IsUltrametricDist Ω]
namespace v791991

omit [IsUltrametricDist Ω] in
theorem v241572 {p q : Ω} (hp : ‖p‖ ≤ 1) (hq : ‖q‖ ≤ 1) (h : ‖p * q‖ = 1) : ‖p‖ = 1 := by
  rw [norm_mul] at h
  have := norm_nonneg p
  have := norm_nonneg q
  nlinarith

end v791991

open v791991
end w217432
