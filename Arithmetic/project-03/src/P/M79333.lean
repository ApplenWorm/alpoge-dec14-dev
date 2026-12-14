import P.M46456
import P.M61107
import P.M17294
import P.M37072

namespace w439130.G
open w357961 w357961.w560388 w357961.w075803

theorem w375316 (h : w016441) (R : w913560) : Nonempty (v818032 w095491 R) := by
  obtain ⟨m⟩ := h
  obtain ⟨A⟩ := w811547 m
  obtain ⟨d⟩ := w378748 A
  obtain ⟨C, hA⟩ := d.w988221
  obtain ⟨S, -, -, hS⟩ := w478078 d hA (θ := 1 / 2) le_rfl one_half_lt_one R
  exact ⟨⟨S, hS, hS.mono fun _ hp => hp.normal⟩⟩

end w439130.G
