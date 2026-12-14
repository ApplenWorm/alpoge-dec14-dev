import P.M12069
import P.M33904
import P.M81696
import P.M91374
import P.M19015

namespace w823596

theorem w892275 : ∃ (_ : Primcodable w340002) (_ : w686899.w064767) (e : w262670) (ε : w340002 →+* ℂ),
    w618655 e ∧ w632472 ε := by
  obtain ⟨_, h⟩ := w936750 w597271
  obtain ⟨e, he⟩ := w455671 w597271 w779189
  obtain ⟨ε, hε⟩ := w513030
  exact ⟨_, h, e, ε, ⟨h.add, h.mul, w779189, he⟩, hε⟩

end w823596
