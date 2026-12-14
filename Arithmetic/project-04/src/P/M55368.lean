module
public import P.M37826

@[expose] public section

namespace w387988

theorem w019208 {K : Type} [Field K] [IsAlgClosed K] (ι : K →+* ℂ) {z : ℂ}
    (hz : IsAlgebraic ℚ z) : z ∈ ι.range := by
  have : CharZero K := ι.charZero
  have hp : minpoly ℚ z ≠ 0 := minpoly.ne_zero hz.isIntegral
  have w432456 : (((minpoly ℚ z).map (algebraMap ℚ K)).map ι).IsRoot z := by
    rw [Polynomial.map_map, Subsingleton.elim (ι.comp (algebraMap ℚ K)) (algebraMap ℚ ℂ),
      Polynomial.IsRoot, Polynomial.eval_map_algebraMap, minpoly.aeval]
  exact (IsAlgClosed.splits _).mem_range_of_isRoot
    (Polynomial.map_ne_zero hp) w432456

end w387988
