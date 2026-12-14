import Mathlib
import P.M79029
import P.M84816
import P.M14008
import P.M54508
import P.M38374

namespace v648205.v879065

open NumberField

variable {K : Type*} [Field K] [NumberField K]

def w136001 (c : v648205.w043154 K) : w920300.w043154 K where
  toFun := c.toFun
  modulus := c.modulus
  w340140 := c.w340140
  w980209 := c.w980209
  map_top := c.map_top
  map_mul := c.map_mul
  norm_le_one := c.norm_le_one
  eq_zero_iff := c.eq_zero_iff
  map_span := c.map_span

def w828087 (c : w920300.w043154 K) : v648205.w043154 K where
  toFun := c.toFun
  modulus := c.modulus
  w340140 := c.w340140
  w980209 := c.w980209
  map_top := c.map_top
  map_mul := c.map_mul
  norm_le_one := c.norm_le_one
  eq_zero_iff := c.eq_zero_iff
  map_span := c.map_span

theorem w797686 : w920300.w230043 := v648205.w797686

theorem w931557 : w920300.w632576 :=
  fun K _ _ c => v648205.w931557 K (w828087 c)

theorem w302545 : w920300.w590000 := by
  intro K L _ _ _ _ _ _ ψ
  obtain ⟨c, h1, h2⟩ := v648205.w302545 K L ψ
  exact ⟨w136001 c, h1, h2⟩

end v648205.v879065
