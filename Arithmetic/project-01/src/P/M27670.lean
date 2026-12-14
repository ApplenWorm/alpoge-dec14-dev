import P.M57935
import P.M68301
set_option autoImplicit false

namespace w803620.w142994

theorem w448930 : w803620.w748625 := fun w102785 sub down lift _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ φ _ fg w320200 w269440 sj lo c r gt =>
  w265582 φ sj c w102785 sub down lift fg w320200 w269440 lo r gt
theorem w144016 : w803620.w135438 := by
  intro sub w265582 k Ω R _ _ _ _ _ _ _ _ fg tr O S _ _ φ sj lo c ⟨t, ht⟩ w627172 gt
  obtain ⟨-, n, w, -, -, -, w202979, -⟩ := id gt
  obtain ⟨u, y, bu, w269440⟩ := w218721 φ sj c lo tr ht w627172 w202979
  exact w265582 k Ω R S Unit (Fin n) u y () O φ (fun j => (j.2 rfl).elim) fg bu w269440 sj lo c (fun j => (j.2 rfl).elim) (ext sub _ gt)

end w803620.w142994
