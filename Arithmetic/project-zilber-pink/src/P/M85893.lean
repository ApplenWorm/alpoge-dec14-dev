import P.M63483

namespace w439130.v274497

theorem w459610 : w096169 := by
  intro k σ ι ι' _ _ _ _ f x V g g' hg ⟨S, o, o', hS, hsum, hC⟩
  refine ⟨S, o, o', hS, le_trans (mul_le_mul_of_nonneg_left hg (Nat.cast_nonneg _)) hsum, fun C w557112 => ⟨?_, ?_⟩⟩
  · intro w hw
    refine (hC C w557112).1 w fun a => ?_
    obtain ⟨c, hc, hl⟩ := hw a
    exact ⟨c, hc, fun l => hl (f l)⟩
  · intro w hw
    exact (hC C w557112).2 w fun a l => hw a (f l)

end w439130.v274497
