import P.M76460
import P.M51342

noncomputable section

namespace w439130.w893729.v024315

open Module w902588 IntermediateField v084879
open scoped NNReal Classical Matrix

theorem w784236 : w925876 := by
  intro K _ _ V
  refine ⟨fun D => w657597.w211147 D V, fun D u h => ⟨w657597.w113527 h, ?_, fun u' => ?_, fun D' u' h' => ?_⟩,
    fun D u n => ?_, fun ι _ s u hs => ?_⟩
  all_goals simp only [w657597.w023851] at *
  · rw [w657597.w176966, map_inv₀, h]
  · rw [h]
  · rw [w657597.w962835, w657597.w247293, map_mul, map_div₀, h, h']
    exact ⟨rfl, rfl⟩
  · rw [w657597.w369150, map_pow]
    exact ⟨fun h => by rw [h], fun hn h => w657597.v336223 hn.ne' h⟩
  · rw [w657597.w546479 hs]

end w439130.w893729.v024315
