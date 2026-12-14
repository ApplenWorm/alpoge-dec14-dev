module

public import P.M04735
import P.M88122

namespace w357961.w534253
end w357961.w534253
open w357961.w534253

@[expose] public section

noncomputable section
open scoped NNReal
namespace w883580
open w357961 w903466 v767560

variable {𝔏 : Type} [w694147 𝔏] (v : w877358 𝔏)

theorem w470221 (z z' : w560912 𝔏) : dist (v.v885041 z) (v.v885041 z') ≤ dist z z' :=
  (v.w453492 z z').1.trans (w560912.w473092 v.w136977 z z')

theorem w098929 (n : v.T.tow738040.X) : v.b (0 : w560912 𝔏) n = 0 := by
  have h := v.w459121 0 n
  have hn : w225675 (0 : w560912 𝔏).w219048 = 0 :=
    le_antisymm ((w560912.w257955 v.w136977 0).trans (by simp)) (by unfold w903466.w225675; exact dist_nonneg)
  rw [hn, zero_mul] at h
  exact abs_nonpos_iff.1 h

end w883580
