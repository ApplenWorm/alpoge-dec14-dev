module

public import P.M05715
public import P.M12868
public import P.M74067

@[expose] public section

namespace w883580.w129986

theorem w852328 (hB : w110701) (w051453 : RiemannHypothesis) :
    w073428 := by
  intro N _ χ s hs h
  by_cases hχ : χ = 1
  · subst hχ
    exact w622296 w051453 N hs (h.resolve_left fun h' => h' rfl)
  · exact w401319 hB hχ hs

end w883580.w129986
