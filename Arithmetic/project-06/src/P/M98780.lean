module
public import P.M17540

@[expose] public section

namespace w439130.V.w052580

theorem w054796 : w930427 := by
  intro k K _ _ _ _ _ n ⟨s, hs⟩
  have : IsScalarTower ℚ k K := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  exact ⟨s, (Algebra.IsAlgebraic.isTranscendenceBasis_iff ℚ k).2 hs⟩

end w439130.V.w052580
