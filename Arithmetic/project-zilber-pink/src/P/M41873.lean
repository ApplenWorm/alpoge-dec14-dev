import P.M86607
import P.M42851

set_option autoImplicit false
namespace w399838.w814828
open w581521 w581521.w438664 w399838.Y
def w408907 [w028937] : Prop := ∀ {D : w063846} {C : D.v410370} (s : w380013.w681938) {K N} (g : w933418.w132440 C s.s K N) [FiniteDimensional ℚ K] {ζ : ℂ}, IsAlgebraic ℚ ζ →
  let S := (w943200 C).v873474 ((w943200 s).v873474 ((w943200 g).v873474 (w943200 ζ)))
  w213904 S (v836415 1) w943200 fun n : ℕ => w213904 S (v836415 1) w943200 fun c : ℕ => ∃ r : Fin n → g.R,
    (∀ S : Subring g.R, (∀ i, r i ∈ S) → ∀ a, a ∈ S) ∧ ∀ x y E k η, g.w662836 x y E → C.w231743 k y →
      C.v489348 k y η → ∃ k' : H.w870640, k ≤ k' ∧ FiniteDimensional ℚ k' ∧ Module.finrank ℚ k' ≤ c * Module.finrank ℚ k ∧
        ∀ i : Option _, i.elim ζ (x ∘ r) ∈ k' ∧ w630828 (c * (η + 1)) (i.elim ζ (x ∘ r))
end w399838.w814828
