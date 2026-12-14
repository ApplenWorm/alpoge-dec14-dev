import P.M20782
import P.M80547
set_option autoImplicit false
open MvPolynomial
namespace w675311
theorem w073742 : w800738 → v876945 := fun w841755 s N _ k _ _ F Y _ hY => by
  obtain ⟨g, y, Z, w512847, cm, e⟩ := w909238.split Y
  have h0 : w393319 (Matrix.diagonal y + Z) (w547636 g.val F) = 0 := by
    rw [(w841755 s N k F).2.2.2.2.2.2.2.1, ← e, hY, w547636, map_zero]
  have := w909238.both y Z w512847 cm (w547636 g.val F) h0
  exact ⟨g, y, Z, w512847, e, this⟩
end w675311
