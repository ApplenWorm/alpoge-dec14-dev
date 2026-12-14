import P.M82975
import P.M10104

theorem w341306.w158227 : w341306.w321121 → w341306.w523715 := by
  intro h n d d3 K _ _ S
  obtain ⟨c, h⟩ := h n d (Module.finrank ℚ K) d3
  exact ⟨(w341306.w891328.fin (w341306.w891328.w831843 _)).toFinset, fun F f r => (h K rfl S F f r).imp fun a => .imp fun g u => (Set.Finite.mem_toFinset _).2 ⟨w341306.w891328.hom f a g.val, u⟩⟩
