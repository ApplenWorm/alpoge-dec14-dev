import P.M14607
import P.M27899

set_option autoImplicit false
noncomputable section
namespace w228282.w938219
open Matrix Complex w810138 Filter Topology
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g r : ℕ}
open MvPolynomial

theorem w866842 (c0 : w810138.w468798.v458626) (K : Subfield ℂ) : w938601 K := by
  intro κ _ N x j hind halg
  exact w228282.w260135.w675311.w335210 (a := fun i => x (j i)) c0 x j (fun _ => rfl) hind
    (w228282.w260135.w675311.w553268 hind x fun k h => (hind.option_iff_transcendental (x k)).1 h (halg k))

theorem w649633 : w486896 → w326116 → w582045 → w920562 → w350316 → w228282.w780877 → w228282.w703110 :=
  fun G L K B _ _ => w060336 (w866842 G.c0 _) L K B

end w228282.w938219
