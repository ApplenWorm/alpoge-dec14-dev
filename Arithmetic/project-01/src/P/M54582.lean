import P.M89480
import P.M14764
set_option autoImplicit false

namespace w803620.w234566
theorem map : w803620.w123733 := by
  intro sub w136255 w817982 k K W _ _ _ _ _ _ _ f g
  have := w817982 k W inferInstance g
  refine fin ((w136255 k K f).subset ?_)
  rintro _ ⟨φ, rfl⟩
  exact sub k k φ.fieldRange W φ.equivFieldRange.toAlgHom g (v704198 φ.equivFieldRange g.1) (v784864 φ.equivFieldRange)
end w803620.w234566
