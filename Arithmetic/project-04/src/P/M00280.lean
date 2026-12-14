module
public import P.M57519
public import P.M72171
public import P.M68935

@[expose] public section

namespace w439130.v875870
open w667230

theorem w346958 : w370858 := by
  intro hP hE hD hC k _ _ V A hA
  by_cases h : Algebra.IsAlgebraic (w370858.w705298 A) V.K
  · obtain ⟨m, s, s', hs, hind⟩ := w370858.w533822 hE hD A h
    obtain ⟨m₀, hm₀, f₀, hf₀, hs₀⟩ := w370858.w397416 A hA
    exact w370858.w618957 A m s s' (fun i => (hs i).2) hind hm₀ hf₀ hs₀
  · rw [Algebra.isAlgebraic_def] at h
    simp only [not_forall] at h
    obtain ⟨y, hy⟩ := h
    exact absurd hA (w370858.w466744 hP hE hD hC A hy)

end w439130.v875870
