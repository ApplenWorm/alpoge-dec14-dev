import P.M35785

namespace w439130.w906888.v285448
open w949381

theorem w298289 : w274995 := by
  intro ι κ _ _ n s k x r hr
  obtain ⟨i, -, rfl⟩ := List.mem_map.1 hr
  exact (List.length_map _).trans_le <| (List.length_filter_le _ _).trans <| by simp

end w439130.w906888.v285448
