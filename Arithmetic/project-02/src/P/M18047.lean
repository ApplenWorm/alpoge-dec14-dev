import P.M41094
import P.M11281
import P.M73269

namespace w439130.w705092.w113691

theorem w436464 : w900437 :=
  have s := Field.w652370
  have p := s.w160900 s.closure
  ⟨s.closure, p, s.w370232 s.closure p, s.w658876 w541206.v476208.v205952 s.closure p (s.w370232 s.closure p),
    Field.w776098, Field.w084354.w199792⟩

theorem w852761 : Field.w084354.v494048 ∧ Field.w084354.w817281 :=
  ⟨Field.w084354.w652370.slope Field.w652370.closure, Field.w084354.w652370.w379324 w541206.v476208.v205952⟩

theorem w291823 (s g : ℕ) (pos : 0 < g) (le : g ≤ s) :
    ∃ B, w308967 g s (1 + 1 / (s + 1)) (1 + 1 / (s + 1)) B :=
  ⟨_, (w267110 _ _ _ _).1 (w485762 s g pos le)⟩

end w439130.w705092.w113691
