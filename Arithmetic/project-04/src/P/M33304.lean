module
public import P.M39924
import P.M30986
import P.M67684
import P.M70419

@[expose] public section

namespace w387988.v622112

open w351061 IsDedekindDomain NumberField Real Module UpperHalfPlane Matrix
open scoped MatrixGroups

theorem w982977 : w540610 := by
  intro F _ _ W p _ _ h
  obtain ⟨hΔ, w624850, -, hN⟩ := h
  obtain ⟨L, _, _, ⟨f⟩⟩ := w095760 W p hΔ
  exact ⟨L, inferInstance, inferInstance,
    f.w546640 ⟨w842179 hΔ w624850, w718211 hΔ w624850⟩ hN⟩

end w387988.v622112
