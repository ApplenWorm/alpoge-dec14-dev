module
public import P.M54281

@[expose] public section

namespace w439130.v262029.v131027

open w387988 Matrix

theorem w870227 {p : ℕ} {J : Matrix (Fin 2) (Fin 2) (ZMod p)}
    (w513829 : w903213 J) : J.det ≠ 0 ∧ J 1 0 ≠ 0 := by
  refine ⟨by simpa using w513829.2 0, fun h0 => w513829.2 (J 0 0) ?_⟩
  have w206190 : J 1 1 = -J 0 0 := by
    have h := w513829.1
    rw [Matrix.trace_fin_two] at h
    linear_combination h
  rw [Matrix.det_fin_two, h0, w206190]
  ring

theorem w189543 (h : w553679) : w082890 := by
  intro p _ K _ ψ J s V Z ν c hψ hp w513829 hs w713276 hg hV w798665 hν w306409 w512847 hc
  obtain ⟨w557112, w754179⟩ := w870227 w513829
  exact h p K ψ J s V Z ν c hψ hp w513829.1 w557112 w754179 hs w713276 hg hV w798665 hν w306409 w512847 hc

end w439130.v262029.v131027
