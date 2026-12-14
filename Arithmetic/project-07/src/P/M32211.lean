module
public import P.M88718

@[expose] public section

namespace w439130.v648205.w626428

theorem w385827 : w320799 := by
  intro w473158 w694968 f hf
  have hbdd : BddBelow (Set.range (val f)) := by
    refine ⟨0, ?_⟩
    rintro _ hr
    rw [hf] at hr
    obtain ⟨n, rfl⟩ := hr
    exact Nat.cast_nonneg n
  obtain ⟨n, hn⟩ := w694968 f (w473158 f hbdd)
  exact hn (hf ▸ ⟨n, rfl⟩)

end w439130.v648205.w626428
