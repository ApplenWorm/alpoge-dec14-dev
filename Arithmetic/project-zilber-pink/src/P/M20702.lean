import P.M20525
import P.M86607
import P.M84874
import P.M02019
set_option synthInstance.maxSize 9999
set_option exponentiation.threshold 999
set_option linter.all false
variable [w399838.w814828.w028937]
set_option autoImplicit false
noncomputable section
namespace w581521.w851932
open Polynomial IntermediateField NumberField
open w692049 (w793557 w269440)
open w293723 (w686899)
open Top (w559729)
open Top.w959494
variable {k E : w559729} {σ τ : w509195} {p : ℕ} {v : w793557 p}
theorem w316467 (E : w559729) [FiniteDimensional ℚ E] : w399838.Y.w213904 (w399838.Y.w943200 E) (w399838.Y.v836415 1) w399838.Y.w943200 fun N => 0 < N ∧ ∀ σ : w509195, v050344 E (σ ^ N) :=
  w399838.w814828.v132842 1 (w012059 E) fun R b ⟨r, l, z, a, e⟩ => ⟨_, w399838.w693945.w249014 (j := 0) b l, r.factorial_pos, e ▸ w399838.w814828.v129527.w294527 r z a⟩
end w581521.w851932
