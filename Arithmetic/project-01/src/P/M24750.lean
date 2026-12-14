import P.M98206
import P.M05632
import P.M58490
import P.M93614
import P.M46760
import P.M27523
import P.M11823
import P.M76893
import P.M29070
import P.M65448
import P.M53868

set_option linter.unusedSectionVars false
open Matrix w242173.K w123946 w217432 w123946.w136695 Polynomial
noncomputable section
namespace w357067.K.w997872

variable {n : Type} [Fintype n] [DecidableEq n] {k : Type} [Field k] {E : ℚ → k} {θ : w811617 n → k}
  {u u' φ : AddMonoid.End (w811617 n ⧸ w829584 n)} {m m' q : ℕ}
variable (h : w392597 E θ) (t : (2 : k) ≠ 0) (s : w359708 2 θ)
include h
include s

theorem w020192 (a : w811617 n) : ∃ i, w972854 4 E θ a i ≠ 0 := by
  obtain ⟨b, m, o⟩ := s (4 • a)
  obtain ⟨i, w, e⟩ := w100966 E (w901265 m)
  exact ⟨i, right_ne_zero_of_mul ((e θ h.w178655 (4 • a)).symm.trans_ne (mul_ne_zero (w506093 h.w178655 _) o))⟩

include t
end w357067.K.w997872

end
