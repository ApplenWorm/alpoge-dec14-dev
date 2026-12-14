import P.M45190
import P.M90265
import P.M85766

theorem w001137.w002222 (H : v648205.v724991) : w386345.w632332 := ⟨⟨1 / 2, one_half_pos, fun K _ _ =>
  let ⟨Z, a, b, c⟩ := H.w535623 K
  ⟨Z, a.differentiableOn, b, fun s h z => by have := c s (by linarith) z; linarith⟩⟩, w001137.w418043 (v648205.w085756 H)⟩
theorem w001137.both : w386345.w632332 := w001137.w002222 v648205.v879065.w954083
