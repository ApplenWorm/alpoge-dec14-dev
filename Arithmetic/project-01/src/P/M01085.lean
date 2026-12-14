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
import P.M77920
import P.M79483
import P.M39144
import P.M57335

set_option linter.unusedSectionVars false
open Matrix w242173.K w123946 w217432 w123946.w136695 Polynomial
noncomputable section
namespace w357067.K.w997872

variable {g q N : ℕ} {k : Type} [Field k] {E : ℚ → k} {θ : w811617 (Fin g) → k}
  {φ : AddMonoid.End (w811617 (Fin g) ⧸ w829584 (Fin g))} (h : w392597 E θ) (t : (2 : k) ≠ 0) (s : w359708 2 θ) (r : w841992 E)
include h t s r

theorem inj (z : (N : k) ≠ 0) {b b' : w811617 (Fin g)} (o : N • ((b : w811617 (Fin g) ⧸ w829584 (Fin g)) - b') = 0) {c : k}
    (e : w972854 4 E θ b = c • w972854 4 E θ b') : (b : w811617 (Fin g) ⧸ w829584 (Fin g)) = b' := by
  obtain ⟨d, e⟩ := w239205.T.w412147.w804858 (w239205.T.w389528 h.w178655 le_rfl t s) e (-b')
  rw [add_neg_cancel, ← sub_eq_add_neg] at e
  exact QuotientAddGroup.eq_iff_sub_mem.2 (w239205.T.w954679 h.w178655 Nat.prime_two t s r z
    ((QuotientAddGroup.eq_zero_iff _).1 o) e)

end w357067.K.w997872

end
